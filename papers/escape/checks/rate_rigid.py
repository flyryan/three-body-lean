from pathlib import Path
import runpy
globals().update({n:s for n,s in runpy.run_path(str(Path(__file__).with_name('rate_fibre.py'))).items() if n[0]!='_'})

if __name__=='__main__':
    count=bending=0
    for p,m in diagrams():
        x,y=cycle(p)[:2]
        n=cross(x,y)
        for t in [F(2),F(-3),F(-1,2),None]:
            Q=center(m,[O,x,add(x,scale(t,x) if t is not None else y)])
            for omega in (n,x,add(x,n),O):
                U=[cross(q,omega) for q in Q]
                for A,B in ((x,O),(O,cycle(Q)[1]),(cycle(Q)[1],x)):
                    Z=impulse(m,A,B)
                    assert spin(m,Q,Z)==O and work(m,U,Z)==0
                    for k in (-1,2):
                        V=displace(U,k,Z)
                        assert spin(m,Q,V)==spin(m,Q,U)
                        assert kinetic(m,V)==kinetic(m,U)+k*k*kinetic(m,Z)>kinetic(m,U)
                        count+=1
            if t is None:continue
            for z in (n,cross(n,x)):
                U=center(m,[O,O,z])
                W=impulse(m,scale(-t,z),z)
                assert all(not dot(a,b) for a,b in zip(cycle(Q),cycle(U)))
                assert spin(m,Q,W)==O and work(m,U,W)==dot(z,z)>0
                V=displace(U,-work(m,U,W)/kinetic(m,W),W)
                assert same(m,Q,U,V) and V!=U
                bending+=1
    print(f'PASS {count} strict energy increases, {bending} lineup bends with zero length rates')
