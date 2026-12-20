"""Independent integer tests for the proposed Euler-root trace obstruction. Python 3 only."""
from fractions import Fraction as Q
from itertools import permutations, product


def trim(f,p):
    f=[x%p for x in f]
    while f and not f[-1]:f.pop()
    return f


def rem(f,g,p):
    f=trim(f,p)
    while len(f)>=len(g):
        a=f[-1]*pow(g[-1],-1,p)%p
        d=len(f)-len(g)
        for i,b in enumerate(g):f[d+i]-=a*b
        f=trim(f,p)
    return f


def coprime(f,g,p):
    while g:f,g=g,rem(f,g,p)
    return len(f)==1


def irreducible(f,p):
    # A reducible polynomial of degree 5 has a factor of degree 1 or 2.
    # These are precisely the irreducible factors of X^(p^2)-X.
    g=trim(f,p)
    if len(g)!=6:return False
    def mul(x,y):
        z=[0]*(len(x)+len(y))
        for i,v in enumerate(x):
            for j,w in enumerate(y):z[i+j]+=v*w
        return rem(z,g,p)
    h=[1]
    t=[0,1]
    n=p*p
    while n:
        if n%2:h=mul(h,t)
        n//=2
        t=mul(t,t)
    h=h+[0]*(2-len(h))
    h[1]-=1
    return coprime(g,trim(h,p),p)


def euler(a,b,c):
    return [-(b+c),-(2*b+3*c),-(b+3*c),3*a+b,3*a+2*b,a+b]


def first(a,b,c,s):
    return -(a+b)+c*(1/s**2-1/(1+s)**2)


def turn(a,b,c,s):
    return a-(b+c)/s**2-a/(1+s)**2-s*first(a,b,c,s)


def tests():
    primes=[p for p in range(2,300) if all(p%k for k in range(2,p))]
    starts=0
    examples={}
    tested=0
    positive=0
    caught=0
    for a,b,c in product(range(1,7),repeat=3):
        E=euler(a,b,c)
        cert=next((p for p in primes if irreducible(E,p)),None)
        tested+=1
        positive+=cert is not None
        if a==c:
            assert sum(E)==0 and cert is None
            caught+=1
        if sorted((a,b,c))==[2,3,5]:
            assert cert
            examples[a,b,c]=cert
        for s in [Q(1,4),Q(1),Q(7,4),Q(3),Q(-3,2),Q(-1,3)]:
            poly=sum(y*s**i for i,y in enumerate(E))
            assert s**2*(1+s)**2*turn(a,b,c,s)==poly
            slope=a+b+c*(1/s**2-1/(1+s)**2)+2*(b+c)/s**3+2*(a+c)/(1+s)**3
            assert sum(i*y*s**(i-1) for i,y in enumerate(E))==(
                s**2*(1+s)**2*slope+2*s*(1+s)*(1+2*s)*turn(a,b,c,s))
            U,V,W,Z=a-b,b+c,b-a-c,c+3*b
            poly2=U*s**3*(1+s)**3+V*s*(1+s)*(1+2*s)+W*(1+s)**3+Z*s**3
            M=Q(U,a+b)
            L=M*Q(b,a+b)
            residual=poly2-(M*s+L)*poly
            coeff4=3*U-(3*a+b)*M-(3*a+2*b)*L
            assert (a+b)*coeff4==-a*b*M
            assert residual==coeff4*s**4+(U+2*V+W+Z+(b+3*c)*M-(3*a+b)*L)*s**3+(
                 3*V+3*W+(2*b+3*c)*M+(b+3*c)*L)*s**2+(
                 V+3*W+(b+c)*M+(2*b+3*c)*L)*s+W+(b+c)*L
            starts+=1
    assert set(examples)==set(permutations((2,3,5)))
    assert starts==1296 and caught==36 and tested==216
    print("PASS",starts,"exact force, slope and coefficient checks.",positive,"of",tested,
          "integer mass triples have a prime certificate below 300.",caught,"symmetric controls rejected.")
    print("Ordered mass triples and primes for degree five",sorted(examples.items()))
    print("Each certificate proves irreducibility over the rationals. A missing certificate is inconclusive.")


if __name__=="__main__":tests()
