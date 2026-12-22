from pathlib import Path
import runpy
globals().update({n:s for n,s in runpy.run_path(str(Path(__file__).with_name('exit_spin_plane.py'))).items() if n[0]!='_'})

from itertools import combinations
O=tuple(F(0) for _ in I)
def center(m,Q):
    c=scale(F(1,sum(m)),add(*(scale(a,w) for a,w in zip(m,Q))))
    return [sub(x,c) for x in Q]
def spin(m,Q,V):
    return add(*(scale(a,cross(x,v)) for a,x,v in zip(m,Q,V)))
def flat(Q,V):
    cols=cycle(Q)[:2]+cycle(V)[:2]
    return all(dot(cross(a,b),c)==0 for a,b,c in combinations(cols,3))
def snapshots():
    for p,m in diagrams():
        u,q,r,J,k,h,area=sample(p,m)
        n=scale(1/area,cross(u[0],u[1]))
        for positions in (p,[O,u[0],scale(-2,u[0])]):
            Q=center(m,positions)
            for bump in (0,1,-3):
                V=center(m,[add(u[0],scale(bump,n)),u[1],scale(-3,u[1])])
                yield m,Q,V,n
if __name__=='__main__':
    closed=moved=straight=0
    for m,Q,V,n in snapshots():
        L=spin(m,Q,V)
        B=flat(Q,V)
        assert B==all(dot(n,v)==0 for v in V)
        if not B:
            assert L!=O
            moved+=1
            straight+=cross(*cycle(Q)[:2])==O
        else:
            assert cross(L,n)==O
            closed+=1
        assert B==flat([add(q,scale(3,v)) for q,v in zip(Q,V)],V)
        assert B==flat([add(q,n) for q in Q],[sub(v,n) for v in V])
    print(f'PASS {moved} spatial snapshots including {straight} straight placements, {closed} planar controls')
