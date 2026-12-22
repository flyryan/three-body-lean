"""Reconstruct 25 modules in memory, checking pinned SHA-256 hashes.

python3 -B check.py [path/to/three-body-lean]
python3 -B check.py --show Seven
No sources or build outputs are written. Python 3.10 or later.
"""
import argparse
import hashlib
import sys
from pathlib import Path

from emit import sources

def main():
    if not __debug__:
        raise SystemExit('Run Python without -O to enable arithmetic checks.')
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument('repository', type=Path, nargs='?')
    args.add_argument('--show', metavar='MODULE', help='one short module name, e.g. Twenty4')
    opt = args.parse_args()
    lines = Path(__file__).with_name('Baseline.sha256').read_text().splitlines()
    expected = dict(reversed(x.split('  ')) for x in lines)
    assert len(expected) == len(lines) == 25
    total = (0, 0)
    chosen = None
    for name, text in sources():
        path = f'ThreeBody/SpaceFlyoutCoulombImpactRow{name}.lean'
        data = text.encode('utf-8')
        if hashlib.sha256(data).hexdigest() != expected.pop(path):
            raise ValueError(f'{path} does not match the reference digest')
        if opt.repository and (opt.repository/path).read_bytes() != data:
            raise ValueError(f'{path} differs in supplied checkout')
        total = total[0]+len(text.splitlines()), total[1]+len(data)
        if name == opt.show:
            chosen = data
    assert not expected and total == (4914, 213895)
    if opt.show is None:
        print(f'25 sources matched, {total[0]:,} lines, {total[1]:,} bytes')
    elif chosen is None:
        raise SystemExit('Unknown module')
    else:
        sys.stdout.buffer.write(chosen)

if __name__ == '__main__':
    main()
