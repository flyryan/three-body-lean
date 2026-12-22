"""Verify the six catalogues. With --output, also reconstruct their indexed paths.

Use Python 3.10+ from the same trusted checkout. No network, shell or build.
"""
import argparse
import csv
import hashlib
import zipfile
from contextlib import ExitStack
from pathlib import Path, PurePosixPath

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
GROUPS = ("mechanics", "manuscripts", "validation", "turning", "escape", "reductions")


def checked(name, contents, expected):
    if hashlib.sha256(contents).hexdigest() != expected:
        raise ValueError(f"Checksum mismatch for {name}")
    return contents


def relative(name):
    p = PurePosixPath(name)
    if (not name or p.is_absolute() or str(p) != name or ".." in p.parts
            or any(c in name for c in "\x00\\:\r\n\t") or not p.parts):
        raise ValueError(f"Invalid path {name!r}")
    return p


def local(directory, name):
    target = directory / relative(name)
    if target.resolve(strict=True) != target or not target.is_file():
        raise ValueError(f"Expected a regular file at {target}")
    return target.read_bytes()


def read_zip(archive, name):
    member = archive.getinfo(str(relative(name)))
    if (member.external_attr >> 16) & 0o170000 != 0o100000:
        raise ValueError(f"Expected a regular member at {name}")
    return archive.read(member)


def inspect(archive):
    expected = set()
    for line in read_zip(archive, "SHA256SUMS").decode("utf-8").splitlines():
        h, name = line.split("  ", 1)
        if name in expected:
            raise ValueError(f"Duplicate member {name}")
        checked(name, read_zip(archive, name), h)
        expected.add(name)
    if sorted(expected | {"SHA256SUMS"}) != sorted(archive.namelist()):
        raise ValueError(f"Inventory mismatch for {archive.filename}")
    expected.remove("README.txt")
    return expected


def verify(output):
    if output is not None:
        output.mkdir(mode=0o700, exist_ok=False)
        output = output.resolve(strict=True)
    with ExitStack() as stack:
        bundles = {g: stack.enter_context(zipfile.ZipFile(HERE / f"{g}.zip"))
                   for g in GROUPS}
        members = {g: inspect(z) for g, z in bundles.items()}
        for group in GROUPS:
            paths, owned = set(), set()
            indices = sorted((HERE / "index").glob(f"{group}*.tsv"))
            if not indices:
                raise ValueError(f"No index for {group}")
            for index in indices:
                with index.open(encoding="utf-8", newline="") as stream:
                    rows = csv.reader(stream, delimiter="\t")
                    if next(rows) != ["archived_path", "content_source", "sha256"]:
                        raise ValueError(f"Bad index header in {index}")
                    for name, source, h in rows:
                        path = relative(name)
                        if name.casefold() in paths:
                            raise ValueError(f"Duplicate path {name}")
                        paths.add(name.casefold())
                        if source == "self":
                            data = read_zip(bundles[group], name)
                            owned.add(name)
                        elif source.startswith("repo/"):
                            data = local(ROOT, source[5:])
                        else:
                            other, member = source.split("/", 1)
                            data = read_zip(bundles[other], member)
                        checked(name, data, h)
                        if output:
                            dest = output / group / path
                            dest.parent.mkdir(parents=True, exist_ok=True)
                            with dest.open("xb") as stream:
                                stream.write(data)
            if owned != members[group]:
                raise ValueError(f"Index mismatch for {group}")
            print(f"{group} verified {len(paths)} paths, {len(owned)} stored")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--output", type=Path, help="new directory in a trusted location")
    verify(cli.parse_args().output)
