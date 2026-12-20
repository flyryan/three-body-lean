"""Cross-check the ten-argument reader by direct coordinates and sorting.

From albouy/Wintner, set LEAN_PATH as in the guide, then use
python3 steps/checks/decisions.py. Requires only Python 3.10+ and Lean.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations
from pathlib import Path
import subprocess
import sys

base = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(base/'diagram'))
import tables as original


def repeat_tests():
    for row, answer in original.inputs():
        if answer == "centralGap":
            # All central cases in the old test set are on a line with unit spacing.
            d = sorted(F(x) for x in row[4:])
            assert d == [d[0]*k for k in [1,1,1,4,4,9]]
            answer = "no"
        yield row, answer


def new_tests():
    tiny = F(1,10**160)
    for m in ([63,85,85,63], [1,3,3,1], [63,148,107,126],
              [63,85+63*tiny,85+22*tiny,63+63*tiny],
              [63,85-63*tiny,85-22*tiny,63-63*tiny],
              [F(1,3),F(1,7),F(1,7),F(1,3)]):
        for perm in permutations(range(4)):
            for step in (F(13,9), F(7,211)):
                v = [(5+step*i,3-4*step*i,2+2*step*i) for i in perm]
                weights = [m[i] for i in perm]
                ordered = [a for _,a in sorted(zip(v,weights))]
                squares = [sum((r-s)**2 for r,s in zip(x,y)) for x,y in combinations(v,2)]
                yield weights + squares, ("yes" if ordered == ordered[::-1] else "no")
    for vals in ([195,52,21,780],[600,32,111,960],[320,128,19,1760]):
        for perm in permutations(range(4)):
            for step in (F(2,11), F(111,5)):
                v = [step*[0,2,3,6][i] for i in perm]
                weights = [vals[i] for i in perm]
                acc = [sum(b*(w-x)/abs(w-x)**3 for b,w in zip(weights,v) if w!=x) for x in v]
                rate = (acc[1]-acc[0])/(v[1]-v[0])
                assert all(f-acc[0] == rate*(x-v[0]) for x,f in zip(v,acc))
                squares = [(x-y)**2 for x,y in combinations(v,2)]
                yield weights+squares, "centralGap"
                yield [weights[0]+tiny]+weights[1:]+squares, "no"


def check():
    rows = list(repeat_tests()) + list(new_tests())
    data = ''.join(' '.join(map(str,row))+'\n' for row,ans in rows)
    result = subprocess.run(['lean','--run',str(base/'steps'/'StepsRun.lean'),'--stdin'],
                            input=data, text=True, capture_output=True, check=True)
    answers = result.stdout.splitlines()
    if len(answers)!=len(rows):
        raise ValueError(len(answers),len(rows),result.stderr[:200])
    tally=Counter()
    for (row,ans),actual in zip(rows,answers):
        if actual.split()[0]!=ans:
            raise ValueError(row,ans,actual)
        tally[ans]+=1
    print('PASS',len(rows),dict(sorted(tally.items())))


if __name__=='__main__':
    check()
