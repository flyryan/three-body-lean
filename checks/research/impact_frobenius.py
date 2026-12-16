#!/usr/bin/env python3
"""Generate Lean Frobenius proofs for two large polynomial reductions.

All lists are in ascending degree. Python proposes values and witnesses only.
The generated Lean files must compile and replay with the stated inputs.
Example (after building ThreeBody.SpaceRarityPackOrbit) from the library root:

    python3 impact_frobenius.py 71 ThreeBody/SpatialCriticalResidues.lean out
    python3 impact_frobenius.py 1733 opt401.json out

Only Python's standard library is needed. Each proposed quotient is negated
modulo p so that the verifier can use unsigned carry-free multiplication.
"""
import argparse
import hashlib
import json
import re
from pathlib import Path

BITS = 48
BASE = 1 << BITS
NS = "ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity"


def encode(coeffs):
    return int.from_bytes(b"".join(t.to_bytes(BITS // 8, "little") for t in coeffs), "little")


def decode(code, p):
    raw = code.to_bytes((code.bit_length() + 7) // 8, "little")
    return trim([int.from_bytes(raw[i:i+6], "little") % p for i in range(0, len(raw), 6)])


def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def divide(p, x, y):
    r = x[:]
    q = [0] * max(0, len(x) - len(y) + 1)
    c = pow(y[-1], -1, p)
    for i in reversed(range(len(q))):
        t = r[len(y) - 1 + i] * c % p
        q[i] = t
        if t:
            for j, v in enumerate(y):
                r[i+j] -= t*v
    return trim(q), trim([v % p for v in r[:len(y) - 1]])


def inverse(p, h, m):
    a, b, u, v = m[:], h[:], [], [1]
    while b:
        q, r = divide(p, a, b)
        z = decode(encode(q) * encode(v), p)
        z.extend([0] * max(0, len(u) - len(z)))
        for k, t in enumerate(u):
            z[k] -= t
        a, b, u, v = b, r, v, trim([(-t) % p for t in z])
    if len(a) != 1:
        raise ValueError("There is a common root with X^p-X")
    c = pow(a[0], -1, p)
    return [(c*t) % p for t in u]


def proofs(p, m, period):
    """Compute a power table and the orbit using linear combinations mod p."""
    def reduce(a):
        q, r = divide(p, decode(a, p), m)
        return encode(r), encode([(-v) % p for v in q])

    n = len(m) - 1
    h, q = reduce(BASE**p)
    powers, pairs = [1], []
    for _ in range(1, n):
        v, w = reduce(powers[-1]*h)
        powers.append(v)
        pairs.append((v, w))
    orbit = [BASE]
    for _ in range(period):
        y = sum(a*b for a, b in zip(decode(orbit[-1], p), powers))
        orbit.append(encode(decode(y, p)))
    if orbit[-1] != BASE:
        raise ValueError("Return failed")
    if p == 1733:
        diff = h + (p-1)*BASE
        a = encode(inverse(p, decode(diff, p), m))
        rem, b = reduce(diff*a)
        if rem != 1:
            raise ValueError("Inverse failed")
    else:
        a, b = 0, 0
    return h, q, pairs, orbit, a, b


def data(p, path):
    text = path.read_text(encoding="utf-8")
    if p == 1733:
        z = [int(a) % p for a in json.loads(text)]
        if len(z) != 402 or not z[-1]:
            raise ValueError("Expected a degree-401 polynomial")
    else:
        m = re.search(r"def\s+rest\s*:\s*Row\s*:=\s*\[([0-9,\s]+)\]", text)
        if not m:
            raise ValueError("Expected the degree-399 factor")
        z = [int(a) for a in m.group(1).split(",") if a.strip()]
        if len(z) != 400 or not z[-1] or not all(0 <= a < p for a in z):
            raise ValueError("Unexpected modular input")
    return z


def emit(p, coeffs, period, block):
    h, q, pairs, orbit, a, b = proofs(p, coeffs, period)
    n = len(coeffs)-1
    root = "rest" if p == 71 else "full"
    imports = "public import ThreeBody.SpaceRarityPackOrbit\n"
    if p == 71:
        imports += "public import ThreeBody.SpatialCriticalResidues\n"
    lines = ["module\n", imports, f"/-! # Packed Frobenius certificate modulo {p} -/",
             "@[expose] public section", f"namespace {NS}", f"namespace Mod{p}",
             "open Pack", "set_option maxRecDepth 16384",
             "set_option maxHeartbeats 5000000\n"]
    if p != 71:
        lines += ["def full : Place.Strip.Row := [",
                  ",\n".join("  "+",".join(map(str, coeffs[i:i+20]))
                             for i in range(0, n+1, 20)), "]\n"]
    lines += [f"def modulusCode : ℕ := {hex(encode(coeffs))}",
              f"def firstCode : ℕ := {hex(h)}",
              f"def firstQuotient : ℕ := {hex(q)}",
              "def links : List Pack.Step := [",
              ",\n".join(f"  ({hex(v)},{hex(w)})" for v, w in pairs),
              "]\n",
              f"lemma prepared : basis {p} {n} modulusCode firstCode firstQuotient links=true := by",
              "  decide +kernel\n",
              f"lemma checked_length : (table links).length={n} := by decide +kernel\n",
              f"lemma from_input {{K : Type}} [Field K] [CharP K {p}] (x : K)",
              f"    (hx : Place.Strip.evaluate x {root}=0) : SmallRow x modulusCode 0 := by",
              f"  rw [show modulusCode = modulus {p} {root} by decide +kernel]",
              f"  exact Pack.from_root (p:={p}) (by decide) (by decide) (by decide +kernel) hx",
              "    (by decide +kernel)\n"]
    def tag(i):
        return "Pack.base" if orbit[i] == BASE else f"point{i}"
    indices = list(range(0, period, block)) + [period]
    for i in indices[1:-1]:
        lines.append(f"def point{i} : ℕ := {hex(orbit[i])}")
    lines.append(f"\nlemma field_prime : Nat.Prime {p} := by decide +kernel")
    chunks = []
    for i, j in zip(indices, indices[1:]):
        lines += [f"\ndef trail{i} : List ℕ := [",
                  ",\n".join("  "+hex(v) for v in orbit[i+1:j+1]), "]",
                  f"lemma part{i} : Segment {p} {n} (table links) {tag(i)} {tag(j)} {j-i} := by",
                  f"  refine Pack.segment (l:=trail{i}) field_prime (by decide) (by decide)",
                  "    checked_length (by decide +kernel) (by decide +kernel) ?_",
                  "  decide +kernel"]
        chunks.append(f"part{i}")
    lines += [f"\nlemma closed : Segment {p} {n} (table links) Pack.base Pack.base {period} :=",
              "  " + "".join(f"Pack.Segment.thenStep @{name} (\n  " for name in chunks[:-1])
              + "@" + chunks[-1] + ")" * (len(chunks)-1), ""]
    if p == 71:
        lines += ["theorem rest_orbit {K : Type} [Field K] [CharP K 71] (x : K)",
                  "    (hx : Place.Strip.evaluate x rest = 0) : (fun z : K => z^71)^[393] x=x :=",
                  "  Pack.returns (by decide) (by decide) (from_input x hx) prepared (by decide +kernel) @closed"]
    else:
        lines += [f"def invCode : ℕ := {hex(a)}", f"def invQuotient : ℕ := {hex(b)}",
                  "lemma nontrivial : invert 1733 modulusCode firstCode invCode invQuotient=true := by",
                  "  decide +kernel\n",
                  "theorem full_period {K : Type} [Field K] [CharP K 1733] (x : K)",
                  "    (hx : Place.Strip.evaluate x full = 0) :",
                  "    Function.minimalPeriod (fun z : K => z^1733) x=401 :=",
                  "  Pack.period field_prime (by decide) (by decide) (by decide +kernel)",
                  "    (from_input x hx) prepared (by decide +kernel) @closed nontrivial"]
    lines += ["", f"end Mod{p}", f"end {NS}", ""]
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prime", type=int, choices=(71, 1733))
    parser.add_argument("source", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--block", type=int, default=24)
    args = parser.parse_args()
    p = args.prime
    m = data(p, args.source)
    period = 393 if p == 71 else 401
    result = emit(p, m, period, args.block).encode()
    directory = args.out / "ThreeBody"
    directory.mkdir(parents=True, exist_ok=True)
    target = directory / f"SpaceRarityPack{p}.lean"
    target.write_bytes(result)
    print(p, len(m)-1, period, len(result), hashlib.sha256(result).hexdigest(), target)


if __name__ == "__main__":
    main()
