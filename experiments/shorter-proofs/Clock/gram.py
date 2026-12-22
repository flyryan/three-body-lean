"""Check the regular system by exact polynomial differentiation.

No identities between the state variables are imposed. In particular these
tests include configurations with nonzero defects. The three coordinates of
the outside force are indeterminates. Uses only the Python standard library.
"""
from collections import Counter


class Polynomial(dict):
    def __neg__(self):
        return Polynomial({m: -n for m,n in self.items()})

    def __add__(self, rhs):
        c = Counter(self)
        c.update(as_poly(rhs))
        return Polynomial({m:n for m,n in c.items() if n})

    __radd__ = __add__

    def __sub__(self, rhs):
        return self + -as_poly(rhs)

    def __rsub__(self, lhs):
        return as_poly(lhs) - self

    def __mul__(self, rhs):
        c = Counter()
        for m,n in self.items():
            for u,v in as_poly(rhs).items():
                c[tuple(sorted(m + u))] += n*v
        return Polynomial({m:n for m,n in c.items() if n})

    __rmul__ = __mul__

    def __pow__(self, n):
        assert isinstance(n,int) and n >= 0
        y = as_poly(1)
        for _ in range(n):
            y *= self
        return y

    def diff(self, values):
        c = Counter()
        for m,n in self.items():
            for i,k in enumerate(m):
                for v,a in values[k].items():
                    c[tuple(sorted(m[:i] + v + m[i+1:]))] += n*a
        return Polynomial({m:n for m,n in c.items() if n})


def as_poly(x):
    if isinstance(x, int):
        return Polynomial({(): x} if x else {})
    assert isinstance(x, Polynomial)
    return x


def symbol(k):
    return Polynomial({(k,):1})


def variables(prefix, n):
    return [symbol(prefix+str(i)) for i in range(n)]


def dot(u,v):
    return sum(a*b for a,b in zip(u,v,strict=True))


def test(n):
    i = range(n)
    r,H,h,k = map(symbol,('r','H','h','k'))
    x,p,T,F = [variables(t,n) for t in 'xpTF']
    A = 2*h+dot(x,F)
    D = {'r':H,'H':k+r*A,'h':dot(p,F),'k':as_poly(0)}
    for j in i:
        D['x'+str(j)] = p[j]
        D['p'+str(j)] = T[j]+r*r*F[j]
        D['T'+str(j)] = A*p[j]+r*H*F[j]

    B = [r*T[j]+k*x[j]-H*p[j] for j in i]
    a = dot(x,x)-r**2
    b = dot(x,p)-r*H
    c = dot(x,T)-H**2+k*r
    d = dot(p,p)-2*r*(h*r+k)
    e = dot(p,T)-H*(2*h*r+k)
    f = dot(T,T)-2*h*H**2-k**2

    lhs = B+[a,b,c,d,e,f]
    rhs = [as_poly(0)]*n+[2*b,d+c,e+A*b,2*e,f+A*d+r*dot(F,B),2*A*e+2*H*dot(F,B)]
    def residuals(rule):
        return [L.diff(rule)-R for L,R in zip(lhs,rhs,strict=True)]

    assert not any(residuals(D))
    # Check that the singular acceleration, when multiplied by r^3,
    # can be recovered by algebra alone.
    for j in i:
        assert r*D['p'+str(j)]-H*p[j] == B[j]-k*x[j]+r**3*F[j]

    # Every component matters. Try omitting each nonconstant equation,
    # reversing the force and dropping both terms involving the vector defect.
    controls=0
    for key in D:
        if key=='k':
            continue
        assert any(residuals({**D,key:as_poly(0)}))
        controls+=1
    assert all(bad for bad in (r*dot(F,B), 2*H*dot(F,B)))
    controls+=2
    for j in i:
        key='p'+str(j)
        assert any(residuals({**D,key:T[j]-r*r*F[j]}))
        controls+=1
    # The first three Gram differences can be recovered without
    # integrating three more equations or dividing by r.
    for left,right,correction in [
        (k*b,H*d-r*e,dot(p,B)),
        (k*c,H*e-r*f,dot(T,B)),
        (k*a,H*b-r*c,dot(x,B)),
        (k*k*a,H*H*d-2*r*H*e+r*r*f,dot(B,[k*x[j]+H*p[j]-r*T[j] for j in i])),
    ]:
        assert left==right+correction
        assert left!=right
        controls+=1
    return len(lhs)+n+4, controls


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    ok=wrong=0
    for n in (1,2,3,4,6):
        a,b=test(n)
        print(f'Dimension {n}: {a} identities, {b} negative controls')
        ok+=a
        wrong+=b
    print(f'Passed {ok} identities and rejected {wrong} variants')
