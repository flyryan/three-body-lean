"""Relate normalized lift signs to the positive physical radius at the radial pole."""
from fractions import Fraction as Q
from rational import extract

def width(a,b,h,d):
    # Velocity tips (0,0),(1,h),(2,0) and actual Newtonian acceleration.
    m=(a,b,a)
    v=((0,0),(1,h),(2,0))
    force=[[Q(0),Q(0)] for i in v]
    for i,j,r in [(0,1,d),(1,2,d),(0,2,Q(2))]:
        for z in [0,1]:
            w=(v[j][z]-v[i][z])/r**3
            force[i][z]+=m[j]*w
            force[j][z]-=m[i]*w
    gamma=(force[2][0]-force[0][0])/2
    xx=force[1][0]-force[0][0]-gamma
    yy=force[1][1]-force[0][1]-h*gamma
    assert xx==0 and yy!=0
    w=(yy-h*xx)/d**2
    assert w==2*a*h*(Q(1,8)-1/d**3)/d**2
    assert (xx+h*yy)/d**2==h*w
    return w

def run():
    candidates=((Q(4),Q(3),Q(16),1),(Q(24,71),Q(73,71),Q(1),1),(Q(32,127),Q(129,127),Q(1),-1))
    for k,v,b,missing in candidates:
        h,d=abs(k-1/k)/2,(k+1/k)/2
        a=b*(v*h-1)/2
        assert a>0 and h>0 and d*d==1+h*h and v*v==1+k*k/2
        for change in (0,Q(1,2**70),Q(-1,2**70)):
            A=a+change
            w=width(A,b,h,d)
            # Recover the unscaled residue of the impulse directly at the physical clock.
            # The pole order-four expression multiplies by w^-4 and ds by w.
            plus,minus=extract(h,d,A,b,1,-3)
            pos,neg=(plus,minus) if w>0 else (minus,plus)
            pos,neg=pos/w**3,neg/w**3
            assert (pos==0)==(not change and missing==1)
            assert (neg==0)==(not change and missing==-1)
            if not change:
                print('a b h d',A,b,h,d,'width',w,'zero at',('positive' if pos==0 else 'negative'),'physical radius')
    print('PASS 18 signed values, including a miss on each physical determination and 6 mass perturbations')
if __name__=='__main__':run()
