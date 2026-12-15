"""Reject invalid launch queries and unresolved branch intervals.

Run in a built Lean project root with lean on PATH and LEAN_PATH set.
"""
import subprocess
from pathlib import Path

TESTS = (
    ("Probe", "p 1 1 f -1 1 99999", "launch outside"),
    ("Probe", "p 1 1 i -1 1 199999", "signed spin outside"),
    ("Probe", "p 1 1 i 1 -1 1000000", "reversed"),
    ("Probe", "e -1 1 f 0 0 1", "need p"),
    ("Probe", "p 1 2 f 0 0 1", "need p"),
    ("Probe", "p 1 1 j 1 1 1000000", "expected f"),
    ("Probe", "e 0 1 f 0 1 0", "expected positive integer"),
    ("Distance", "p 1 1 1 0 1000000000000", "reversed"),
    ("Distance", "p 1 1 0 1 1000000000000", "need 0"),
    ("Distance", "p 1 1 1 1 159999999999", "need 0"),
    ("Distance", "p 1 1 1 1 10000000000000000000000000000000000000000000000000", "need 0"),
    ("Distance", "p 1 1 1 1", "expected complete triples"),
    ("Distance", "p 1 1 1 1 0", "expected positive integer"),
    ("Distance", "e -1 1 1 1 1000000000000", "need p"),
)

def main():
    for module, params, message in TESTS:
        src = Path("Wave"+module+".lean")
        cmd = ["lean", "-DwarningAsError=true", "--run", str(src), "192", "6", "6", *params.split()]
        g = subprocess.run(cmd, text=True, capture_output=True)
        if not g.returncode or g.stdout.strip() or message not in g.stderr:
            raise ValueError((cmd,g.returncode,g.stdout,g.stderr))
        print(module, params, "rejected", g.stderr.strip(), flush=True)

if __name__ == "__main__":
    main()
