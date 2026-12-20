"""Read-only exact Taylor probes of the central-line argument at infinity.
Here W is the normalized shape in an auxiliary Kepler clock s.
The analytic substitution is separate from the logarithmic proof used by Lean.
Requires Python 3.10 or later and no third-party packages.
"""
from fractions import Fraction as F
from itertools import permutations

if not __debug__:
    raise RuntimeError("Run without -O")


def product(a, b, k):
    return sum(a[i] * b[k-i] for i in range(k+1))


def inverse_cube(a, k):
    # Binomial substitution around the rational initial distance squared.
    a0 = a[0]
    rest = [F(0)] + [x / a0 for x in a[1:]]
    power = [F(1)] + [F(0)] * k
    scale = F(1)
    out = power[:]
    for i in range(1, k+1):
        power = [product(power, rest, j) for j in range(k+1)]
        scale *= F(-2*i-1, 2*i)
        for j in range(i, k+1):
            out[j] += power[j] * scale
    return out


def expansion(m, X, Y, alpha, beta, gamma, order):
    count = len(m)
    # Centering is unnecessary. Use Taylor coefficients, not derivatives.
    q = [[[x, F(0), F(0)] for x in X],
         [[alpha*x+beta*y, y, gamma*x] for x, y in zip(X, Y)]]
    mu = -moment(m, X, Y, 0)[0]/X[0]
    assert all(a == -mu*x for a, x in zip(moment(m, X, Y, 0),X))
    for k in range(1,order):
        acc = [[F(0)]*3 for _ in X]
        for i in range(count):
            for j in range(i):
                diff = [[row[j][a] - row[i][a] for row in q] for a in range(3)]
                squared = [sum(product(c, c, l) for c in diff) for l in range(k+1)]
                w = inverse_cube(squared, k)
                for a in range(3):
                    jerk = product(w, diff[a], k) / abs(X[j]-X[i])**3
                    acc[i][a] += m[j] * jerk
                    acc[j][a] -= m[i] * jerk
        # (s + mu*s^2/2) W'' = F(W)+mu*W
        lift = mu*(1-F(k*(k-1),2))
        q.append([[(a+lift*x)/(k*(k+1)) for a,x in zip(p,q[k][i])] for i,p in enumerate(acc)])
        for a in range(3):
            assert sum(p[a] * mass for p, mass in zip(acc, m)) == 0
    return q


def determinant(X, Y, Z):
    return sum((1 if (b-a) % 3 == 1 else -1)
               * (X[a]-X[3]) * (Y[b]-Y[3]) * (Z[c]-Z[3])
               for a, b, c in permutations(range(3)))


def volume(q, k):
    return sum(determinant([p[0] for p in q[i]],
                           [p[1] for p in q[j]],
                           [p[2] for p in q[k-i-j]])
               for i in range(k+1) for j in range(k+1-i))


def moment(m, X, Y, k):
    return [sum(m[j]*(x-y)/abs(x-y)**3*((Y[j]-Y[i])/(x-y))**k
                for j, x in enumerate(X) if i != j) for i, y in enumerate(X)]


def wave(beta, n):
    if n == 0:
        return F(1)
    f, g = F(1), -3*beta
    for k in range(1, n):
        f, g = g, (-beta*(2*k+3)*g-(1+beta**2)*(k+2)*f)/(k+1)
    return g


def test(m, X, Y, n):
    m, X, Y = [list(map(F, u)) for u in (m, X, Y)]
    assert not any(determinant(X, Y, moment(m, X, Y, k)) for k in range(n))
    change = determinant(X, Y, moment(m, X, Y, n))
    assert change
    runs = 0
    for alpha in [F(0), F(2, 3)]:
        for beta in [F(0), F(1), F(-1, 2), F(1, 2), F(-7, 12)]:
            for gamma in [F(2, 5), F(11, 3)]:
                q = expansion(m, X, Y, alpha, beta, gamma, 9)
                assert all(volume(q, k) == 0 for k in range(n+3))
                measured = volume(q, n+3)
                expected = -2*gamma*wave(beta, n)*change/(n*(n+1)*(n+2))
                assert measured == expected
                if beta == F(n-1,2) and gamma==F(2,5):
                    next_nonzero = next(k for k in range(n+4,10) if volume(q,k))
                    print("beta",beta,"alpha",alpha,"vanishing order",n+3,
                          "first obstruction",next_nonzero,volume(q,next_nonzero))
                runs += 1
    print("First nonaffine moment", n, "exact checks", runs)



def drive(m,x,i):
    return sum(m[j]*(a-x[i])/abs(a-x[i])**3 for j,a in enumerate(x) if j!=i)


def sign_checks(pts,ms):
    def gap(t):
        qs = [x+t*y for x,y in pts]
        u = [drive(ms,qs,j) for j in range(len(ms))]
        g = u[2]-u[1]-t*(u[0]-u[1])
        assert all(u[i]-u[1]==x*(u[0]-u[1])+y*(u[2]-u[1]) for i,(x,y) in enumerate(pts))
        return g
    a,b=F(0),F(1)
    assert gap(F(1,1000))<0 and gap(F(999,1000))>0
    for k in range(64):
        t=(a+b)/2
        v=gap(t)
        if v==0:
            a=b=t
            break
        if v<0:
            a=t
        else:
            b=t
    assert b-a<=F(1,2**64) and gap(a)<=0<=gap(b)
    print(len(ms),"bodies, central projection in",a,b)


if __name__=="__main__":
    X=[-3,-1,1,3]
    m=[63,85,85,63]
    test(m,X,[2,-3,8,1],1)
    test(m,X,[1,-1,-1,1],2)
    q=expansion(list(map(F,m)),list(map(F,X)),list(map(F,[2,3,-3,-2])),
                F(-1),F(2,7),F(6),12)
    assert all(volume(q,k)==0 for k in range(13))
    pts=[(1,0),(0,0),(0,1)]
    four=pts+[(1,1)]
    sign_checks(four,[85,63,85,63])
    sign_checks(four+[(F(1,2),F(1,2))],[94,378,94,378,63])
    sign_checks(pts+[(2,1),(1,2),(2,2),(1,1)],[4]*6+[7])
    print("Exact central tests passed.")
