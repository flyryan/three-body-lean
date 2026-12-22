from pathlib import Path
import runpy
globals().update({n:s for n,s in runpy.run_path(str(Path(__file__).with_name('exit_spatial.py'))).items() if n[0]!='_'})

def kinetic(m,V):
    return sum(c*dot(v,v) for v,c in zip(V,m))/2
def velocities(m,Q,V,Y):
    a=cycle(Q)[0]
    pulse=[scale(-m[1],a),scale(m[0],a),O]
    for r in range(1,Y+1):
        u=[add(q,scale(r,p)) for q,p in zip(Q,pulse)]
        assert spin(m,Q,u)==O
        k=sum(w*dot(a,b) for w,a,b in zip(m,V,u))/kinetic(m,u)
        yield tuple(sub(v,scale(k,w)) for v,w in zip(V,u))
if __name__=='__main__':
    total=0
    for p,m in diagrams():
        Q=center(m,p)
        n=cross(*cycle(Q)[:2])
        for t in [0,-1,1]:
            V=[add(q,scale(t,cross(n,q))) for q in Q]
            vs=set(velocities(m,Q,V,11))
            assert len(vs)==11 and tuple(V) not in vs
            for U in vs:
                assert center(m,U)==list(U) and kinetic(m,U)==kinetic(m,V)
                assert spin(m,Q,U)==spin(m,Q,V)
                assert all(dot(n,w)==0 for w in U)
                total+=1
        # A polynomial cutting out the slice may miss an extra snapshot.
        # At zero angular momentum rotate both triples away from the plane.
        # The singleton in the other plane would immediately move, so it
        # must not be treated as a preserved competitor.
        e=cycle(Q)[0]
        tau=add(n,e)
        def refl(q):return sub(q,scale(2*dot(tau,q)/dot(tau,tau),tau))
        R=[refl(q) for q in Q]
        assert spin(m,R,R)==spin(m,Q,Q)==O and kinetic(m,R)==kinetic(m,Q)
        assert [dot(a,a) for a in cycle(R)]==[dot(a,a) for a in cycle(Q)]
        assert dot(cycle(R)[0],n) and all(dot(q,n)==0 for q in Q)
    print(f'PASS {total} distinct additional velocities, 150 equal-level off-plane singleton controls')
