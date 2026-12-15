"""Bound the normalized harmonic residual and enclose the prescribed zero spin.

The order N refers to the last power canceled. Computations use only integers,
rational coefficients and outward-rounded dyadic interval arithmetic. The
analytic estimates and domain hypotheses are in README.md.
"""
from functools import lru_cache
from math import isqrt
from fractions import Fraction
from homology import Q, generate, check

R = Q(100001,100000)
MAXK = MAXH = Q(1,100000)
Z0 = Q(10001,5000000)


def gravity_tail(start, parity):
    # Majorize degrees m >= max(start, parity+2) in F (odd) or G (even).
    # The discarded parity is ignored after the first admissible degree.
    n = max(start-2, parity)
    n += (parity-n) % 2
    r = Z0/2
    return (2 if parity else 3)*Z0**2 * r**n * (n+1-n*r)/(1-r)**2


def majorant(terms):
    """Sum absolute coefficient weights grouped by degree and speed power."""
    out = []
    for poly in terms:
        d = {}
        for (a,b,c,q,e,k,i), v in poly.items():
            check(min(a,b,c,q,k) >= 0 and i in (0,1), "polynomial basis")
            key = (a+b+c+q,e,k)
            d[key] = d.get(key,0) + abs(v)
        out.append([(m,e,k,v*R**m*MAXK**k) for (m,e,k),v in d.items()])
    return out


def error(weights, pl, ph):
    """Absolute error from all powers strictly above N, integrated to infinity."""
    N = len(weights)-1
    check(1 <= pl <= ph, "exterior speed bound")
    low, high = Q(98,100)*pl, Q(102,100)*ph
    total = gravity_tail(N+1,1)
    for n,poly in enumerate(weights):
        if not poly:
            continue
        rem = N+1-n
        ft, gt = gravity_tail(rem,1), gravity_tail(rem,0)
        v = Q(0)
        if rem <= 1:
            v += n*Z0*high
        vS = (gt + (MAXH**2*Z0**3 if rem <= 3 else 0))/low
        vX = ft + (MAXH*Z0**2/2 if rem <= 2 else 0)
        vals = Q(0)
        for m,e,k,c in poly:
            amp = c*(high if e >= 0 else low)**e
            vals += amp*(v+vS*abs(e)+vX*m+ft*abs(1+2*n+e-k)/2)
        total += Z0**n * vals
    # R_ext(sigma) >= 500 + 0.24 p sigma, with dt/dsigma = r.
    return total * 500/(Q(24,100)*pl*N)


# All interval endpoints are integers in units of 2^-BITS.
BITS = 240
SCALE = 1 << BITS


def exact(v):
    if isinstance(v,int):
        return v*SCALE, v*SCALE
    a,b = int(v.numerator)*SCALE, int(v.denominator)
    check(b>0, "rational denominator")
    return a//b, -((-a)//b)


def add(x,y):
    return x[0]+y[0], x[1]+y[1]


def neg(x):
    return -x[1], -x[0]


def mult(x,y):
    m = (x[0]*y[0], x[1]*y[1], x[0]*y[1], x[1]*y[0])
    return min(m)//SCALE, -( -max(m)//SCALE )


def sqrt(x):
    check(x[0]>=0, "nonnegative radical")
    return isqrt(SCALE*x[0]), isqrt(SCALE*x[1])+1


def inv(x):
    check(x[0]>0, "positive divisor")
    return SCALE**2//x[1], -((-SCALE**2)//x[0])


def power(x,e):
    if e<0:
        return power(inv(x),-e)
    if e==0:
        return exact(1)
    if e==1:
        return x
    t = power(x,e//2)
    return mult(t,t) if e%2==0 else mult(mult(t,t),x)


def times(*args):
    v = args[0]
    for w in args[1:]:
        v = mult(v,w)
    return v


def energy_speed(e,k):
    ext = add(inv(sqrt(exact(Q(998801,4)))),inv(sqrt(exact(Q(1001201,4)))))
    rhs = add(add(exact(e+1),ext),neg(mult(exact(Q(1,4)),mult(k,k))))
    return sqrt(mult(exact(3),rhs))


@lru_cache(maxsize=None)
def orientation(m,i):
    """Real part of i^i times ((2-i)/sqrt(5))^m for even m."""
    check(m%2==0,"odd degree at launch")
    x,y = 1-i,i
    b = -4 if m>0 else 4
    for _ in range(abs(m)//2):
        x,y = 3*x-b*y,b*x+3*y
    return Q(x,5**(abs(m)//2))


def launch_terms(terms):
    # A=(L-k/2) q, B=(L+k/2) q with q=(2-i)/sqrt(5), L=1/ell.
    poly = {}
    for n,f in enumerate(terms):
        for (a,b,c,d,e,k,i), v in f.items():
            key = (a+c,b+d,e,k, k-2*n-1-e)
            poly[key] = poly.get(key,0) + v*orientation(a+b-c-d,i)/500**n * Q(3,4)**k
    return [(ex,exact(v)) for ex,v in poly.items() if v]


def evaluate(poly, k, p):
    z = mult(k,exact(Q(1,2)))
    L = sqrt(add(exact(1),neg(mult(z,z))))
    variables = (add(L,neg(z)),add(L,z),p,k,L)

    @lru_cache(maxsize=None)
    def cached(i,n):
        return power(variables[i],n)
    v = exact(0)
    for ex,w in poly:
        v = add(v,times(w,*(cached(i,n) for i,n in enumerate(ex))))
    return v


def trap(weights, poly, kind, value, repeats=15):
    check((kind=="p" and value>=1) or (kind=="e" and value>=Q(-2,3)), "input range")
    k0 = exact(Q(1,200000))[1]
    k = (-k0,k0)
    for n in range(repeats):
        if kind == "p":
            p = exact(value)
            pl = ph = value
        else:
            p = energy_speed(value,k)
            pl, ph = (Q(z,SCALE) for z in p)
        rem = error(weights,pl,ph)
        r = exact(rem)[1]
        nxt = add(neg(evaluate(poly,k,p)),(-r,r))
        h = (max(k[0],nxt[0]),min(k[1],nxt[1]))
        check(h[0]<=h[1], "empty intersection with previous enclosure")
        if h == k:
            break
        k = h
    return k,rem


def show(x,places=25):
    y = 10**places
    def number(n):
        return ("-" if n<0 else "")+str(abs(n)//y)+"."+str(abs(n)%y).zfill(places)
    return "["+number(x[0]*y//SCALE)+", "+number(-(-x[1]*y//SCALE))+"]"


def rat(x):
    r = Fraction(x)
    return Q(r.numerator,r.denominator)


if __name__ == "__main__":
    import argparse
    arg = argparse.ArgumentParser()
    arg.add_argument("--order",type=int,default=7)
    arg.add_argument("--speed",nargs="*")
    arg.add_argument("--energy",nargs="*")
    arg.add_argument("--verbose",action="store_true")
    arg.add_argument("--places",type=int,default=24)
    args = arg.parse_args()
    terms = generate(args.order,args.verbose)
    weights,poly = majorant(terms),launch_terms(terms)
    print("order",args.order,"monomials",sum(map(len,terms)),"launch terms",len(poly))
    for kind, tests in [("p",args.speed if args.speed is not None else ["1","5"]),
                        ("e",args.energy if args.energy is not None else ["-1/2","0"])]:
        for x in tests:
            q = rat(x)
            k,e = trap(weights,poly,kind,q)
            print(kind,x,show(k,args.places),"tail <=",show(exact(e),args.places)[1:-1].split(", ")[1],
                  "width bits >=",BITS - (k[1]-k[0]).bit_length(), flush=True)
