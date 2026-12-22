"""Local radial residues from independently interpolated particle derivatives, both real lifts.
The variable w=z+R resolves the conic R^2=z^2+1. Work modulo three primes.
"""
import normal_lock as N
from itertools import product
from math import comb

def radial(u,v,length,a,b,g,e,f,P):
    N.P=P
    dv,inv=N.divide,N.inv
    h,d=dv(v,u),dv(length,u)
    G,J=dv(g,d**3),dv(g,8)
    M=2*a+b
    det=(M*M-b*b*h*h)%P
    assert (d*d-1-h*h)%P==0 and (d*d-4)%P
    den=[1]
    for j in range(4):
        den=N.prod(N.prod(den,[1,0,1]),[-1,-2*h,1])
    xs=[i for i in range(1,36) if N.ev(den,i)][:24]
    ys=[N.ev(den,x)*N.response(x,h,d,a,b,g,e,f)%P for x in xs]
    num=N.interpolate(xs[:17],ys[:17])
    assert all(N.ev(num,x)==y for x,y in zip(xs,ys))
    # Response dz = Response (1+w^-2)dw/2
    num1=N.prod(num,[1,0,1])
    den1=N.prod(den,[0,0,2])
    res=[]
    for r in [d,-d]:
        w=(h+r)%P
        factor=N.shifted(den1,w,8)
        assert not any(factor[:4]) and factor[4]
        got=N.ratio(N.shifted(num1,w,4),factor[4:],4)[3]
        want=(dv(4*a*a*e*f*G*J,M)*(dv(b*b*h*h,2*r**3)-dv(det,d*d*r*(r+h)**2)))%P
        assert got==want,(P,u,v,a,b,e,f,got,want)
        res.append(got)
    assert bool(sum(res)%P)==bool(det*e*f%P)
    assert bool(any(res))==bool(e*f)
    # Remove the first nuisance coefficient without dividing by det.
    avg=(d+h)**2*res[0]+(-d+h)**2*res[1]
    expected=dv(8*a*a*b*b*e*f*G*J*h**3,M*d**2)
    assert avg%P==expected
    if e*f:
        for wrong in [-expected, 2*expected, dv(expected,d), 0]:
            assert avg%P!=wrong%P
    return (det==0 and e*f!=0,sum(x==0 for x in res)==1,e*f==0)

if __name__=="__main__":
    crit=one=zero=total=0
    for P in (1009,1213,2017):
        for (u,v,l),g,(e,f) in product(((3,4,5),(4,3,5),(5,12,13),(8,15,17)),
              (1,3),((1,0),(0,1),(2,-1),(1,1),(1,-1),(-3,2))):
            masses=[(1,2),(2,3),(3,7)]
            if v>u:masses.append((v-u,2*u))
            for a,b in masses:
                c,j,z=radial(u,v,l,a,b,g,e,f,P)
                crit+=c
                one+=j
                zero+=z
                total+=1
    print(f"PASS {2*total} radial residues, {crit} resonances, {one} lone cancellations, {zero} symmetric pairs, {4*(total-zero)} incorrect weighted projections rejected.")
