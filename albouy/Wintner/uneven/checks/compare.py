"""Cross-check the rational line calculator directly from sorted points.

Use Python 3.10+ from albouy/Wintner with LEAN_PATH set as in the guide.
No third-party Python packages are needed.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations
from pathlib import Path
from subprocess import run
import sys

if not __debug__:
    raise ValueError("Run without -O to keep assertions enabled.")
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT/'steps'/'checks'))
import decisions


def force(positions, masses):
    return [sum(m*(y-x)/abs(y-x)**3 for m, y in zip(masses, positions) if x != y)
            for x in positions]


def central(positions, rate):
    # Recover all four masses by direct linear elimination with m_A = 195.
    a = []
    for i, x in enumerate(positions):
        w = [(y-x)/abs(y-x)**3 if y!=x else Q(0) for y in positions]
        a.append(w[1:]+[Q(-1), -rate*x-195*w[0]])
    for col in range(4):
        j = next(i for i in range(col,4) if a[i][col])
        a[col], a[j] = a[j], a[col]
        a[col] = [q/a[col][col] for q in a[col]]
        for i in range(4):
            if i != col:
                a[i] = [q-a[i][col]*t for q,t in zip(a[i],a[col])]
    masses = [Q(195)]+[r[-1] for r in a[:3]]
    assert min(masses)>0 and len(set(masses))==4
    assert force(positions,masses)==[a[3][-1]-rate*x for x in positions]
    return masses


def residue(x):
    if x.denominator % 67 == 0:
        return None
    return (x.numerator * pow(x.denominator,-1,67)) % 67


def verdict(z, m):
    for y, weights in ((z,m), (z[::-1],m[::-1])):
        t = [2*(x-y[0])/(y[1]-y[0]) for x in y]
        a = force(t, [195*Q(w, weights[0]) for w in weights])
        rate = (a[0]-a[-1])/t[-1]
        assert all(f==a[0]-rate*x for x,f in zip(t,a))
        if (residue(t[2]),residue(t[3]),residue(rate)) == (3,6,8):
            return 'no'
    return 'centralGap'


def previous():
    for row, label in decisions.repeat_tests():
        yield row, label
    for row, label in decisions.new_tests():
        if label=='centralGap':
            # In this old uneven family, high/low speed endpoints have d^2=36.
            z = list(map(Q,[0,2,3,6]))
            for m in ([195,52,21,780],[600,32,111,960],[320,128,19,1760]):
                if set(m)==set(row[:4]):
                    label=verdict(z, m)
                    break
            else:
                raise ValueError(row)
        yield row,label


def additional():
    for m in ([195,52,21,780],[2264,32,451,2624],[92,16,13,272]):
        z = list(map(Q,[0,2,3,6]))
        yield list(m)+[4,9,36,1,16,9], verdict(z,m)
    near = Q(67,10**5)
    off = Q(1,67**2)
    for x,y,g in [(0,0,0),(near,0,0),(0,-near,0),(0,0,near),
                  (-near,near,-near),(near**2,-near**2,3*near**2),
                  (0,0,off),(off,0,0),(0,-off,0),
                  (near/67,near/67,near/67)]:
        z = list(map(Q,[0,2,3+x,6+y]))
        m = central(z,8+g)
        label = verdict(z,m)
        for perm in permutations(range(4)):
            for scale in (-Q(67,12),Q(1,67)):
                v = [tuple(shift+k*scale*z[i] for k,shift in zip((3,-2,5),(8,0,-1)))
                     for i in perm]
                squares = [sum((j-k)**2 for j,k in zip(u,w)) for u,w in combinations(v,2)]
                w = [m[i]*scale**2 for i in perm]
                yield w+squares,label
                yield [w[0]+Q(1,10**60)]+w[1:]+squares,'no'


def check():
    old, new = list(previous()),list(additional())
    rows = old+new
    data = ''.join(' '.join(map(str,row))+'\n' for row,_ in rows)
    p = run(['lean','--run',str(ROOT/'uneven'/'LineRun.lean'),'--stdin'],
            input=data, text=True, capture_output=True)
    if p.returncode:
        raise RuntimeError(p.stdout[:400]+p.stderr[:400])
    output = p.stdout.splitlines()
    assert len(rows)==len(output),(len(rows),len(output))
    tally = Counter()
    for (row,expected),actual in zip(rows,output):
        assert actual.split()[0]==expected, (row,expected,actual)
        tally[expected]+=1
    assert len(tally)==6
    print('PASS',len(old),'earlier and',len(new),'new cases,',dict(sorted(tally.items())))


if __name__=='__main__':
    check()
