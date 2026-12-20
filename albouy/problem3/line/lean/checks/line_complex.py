"""Exact arithmetic controls for the nonreal test, including a wrong sign and the harmonic boundary."""
from fractions import Fraction as Q
from itertools import product


def run():
    factors=reductions=conflicts=harmonic=0
    for a,r in product((Q(1),Q(5,2),Q(8,3)),(Q(1,16),Q(1,4),Q(2,5),Q(1,2),Q(1),Q(5,4))):
        b=a*r
        w=4*(a-2*b)*(b+2*a)/(3*(4*a*a+3*a*b+10*b*b))
        T=3*b*b+6*a*b+2*a*a
        w1=(a-2*b)*(b+2*a)/(3*T)
        if 2*b<a:
            assert b*b-4*a*(a+b)<0
            assert 0<w1<w
            conflicts+=1
        elif 2*b==a:
            assert w1==w==0
            harmonic+=1
        else:
            assert w<0
        q=-b*(b+2*a)/T
        assert 6*a*w1*(a+b)-a*b-2*a*a-q*(7*a*b+8*a*a)==0
        for s in map(Q,[-6,-4,-3,-2,1,2,3,4,5,6,7,8]):
            F=-(a+b)+a/s**2-a/(1+s)**2
            P=a-(b+a)/s**2-a/(1+s)**2-s*F
            D=2*(a+b)/s**3+2*a/(1+s)**3-F+2*a/s**2-2*a*s/(1+s)**3
            R=(1+s)**2/s
            quartic=s**2*((a+b)*R**2-b*R+a)
            assert P*s**2*(1+s)**2==(s-1)*quartic
            factors+=1
            for x in (q,Q(0),Q(1),Q(-2)):
                h=(1+s)**3*(a+b)*(F+6*a*w/(1+s)**3-x*D)
                c=6*a*w*(a+b)-a*b-2*a*a-x*(7*a*b+8*a*a)
                d=b*(b+2*a)+x*T
                y=((a+b)*(x+1)*s**2-a*(x+1)*s+2*(a+b)*x)
                assert (h-c-d*R)*s**3 == -quartic*y
                if x==1 and w:
                    assert (h-c+d*R)*s**3 != -quartic*y
                reductions+=1
    print(f"PASS {factors} factorizations, {reductions} reductions, {conflicts} positive conflicts and {harmonic} harmonic limits")


if __name__=="__main__":run()
