from pathlib import Path
import runpy
globals().update({n:s for n,s in runpy.run_path(str(Path(__file__).with_name('exit_scalene_rates.py'))).items() if n[0]!='_'})

def impulse(m,A,B):
    return [scale(F(-1,m[0]),A),scale(F(1,m[1]),sub(A,B)),scale(F(1,m[2]),B)]
def work(m,U,W):return sum(c*dot(x,y) for c,x,y in zip(m,U,W))
def displace(U,t,W):return [add(x,scale(t,y)) for x,y in zip(U,W)]
def same(m,Q,U,V):
    return center(m,V)==list(V) and kinetic(m,V)==kinetic(m,U) and spin(m,Q,V)==spin(m,Q,U)
if __name__=='__main__':
    count=straight=wrong=0
    for m,Q,V,n in snapshots():
        x,y=cycle(Q)[:2]
        for E in (O,n):
            U=displace(Q,F(1,7),[cross(a,E) for a in Q])
            Z=impulse(m,x,O)
            W=impulse(m,scale(dot(y,y),x),scale(-dot(x,x),y))
            assert work(m,U,W)==0 and W!=[O]*3
            assert work(m,U,Z)==dot(x,x)>0
            found=set()
            for s in (-5,-1,0,F(1,9),F(4,3),11):
                Y=displace(Z,s,W)
                r=-work(m,U,Z)/kinetic(m,Y)
                V=displace(U,r,Y)
                assert same(m,Q,U,V) and all(dot(a,n)==0 for a in V)
                assert not same(m,Q,U,displace(U,-r,Y))
                found.add(tuple(V))
                count+=1
                straight+=cross(x,y)==O
                wrong+=1
            assert len(found)==6 and tuple(U) not in found
    print(f'PASS {count} fixed-placement chords, {straight} at lineups, {wrong} sign errors rejected')
