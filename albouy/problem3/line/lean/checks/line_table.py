"""Checks at ordinary snapshots. Generate direct derivatives and test both cleared operators."""
from fractions import Fraction as Q
from itertools import product


def run():
    count=bad=0
    for a,b,c,s,u,v in product((Q(2),Q(7,2)),(Q(1),Q(2),Q(3,2)),(Q(2),Q(3)),
                              (Q(1,4),Q(2,3),Q(1),Q(7,3)),(Q(-1),Q(0),Q(2)),(Q(1),Q(-3,4))):
        J=v-s*u
        if not J:continue
        acc=(b+c/(1+s)**2,-a+c/s**2,-a/(1+s)**2-b/s**2)
        F=acc[1]-acc[0]
        P=acc[2]-acc[1]-s*F
        dot=2*(b+c)/s**3+2*a/(1+s)**3-F+2*c/s**2-2*c*s/(1+s)**3
        B=J*J
        D=2*P-J*u
        DD=2*dot-F-P*u/J
        for r in (0,1):
            z=s+r
            W=1+z if not r else 1-z
            p=2*W**2*z**2*P
            q=2*W**3*z**3*(2*dot-F)
            L=z*B
            H=L+z*z*D
            HH=L+3*z*z*D+z**3*DD
            def check(q):
                return 2*W**4*L*(HH-3*H+2*L)-W**2*p*(H-L)-W*q*L+p*p
            assert check(q)==0 and check(q+1)!=0
            if q:
                assert check(-q)!=0
                bad+=1
            count+=1
    print(f"PASS {count//2} exact snapshots, {count} cleared equations, {count} shifted and {bad} reversed terms rejected")


if __name__=="__main__":run()
