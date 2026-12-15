"""Second check using exact multivariate division, independent real-ball inputs.

The candidate generator is treated as a source of polynomial coefficients.
The recurrence and the generator's power arithmetic are not used here to verify
the differential equation. The body force comes from a real binomial recurrence.
"""
import argparse
from time import monotonic
from flint import arb, acb, ctx, fmpq as frac, fmpq_mpoly_ctx
import homology
import bracket

ctx.prec = 384
P = fmpq_mpoly_ctx.get(("A","B","C","D","s","t","k","i"))
A,B,C,D,s,t,k,i = P.gens()
zero,one = P.constant(0), P.constant(1)
ring = (i**2+1,s*t-1,A*C+B*D-2)
a = frac(1,2)


def verify(b,msg):
    if not b:
        raise ArithmeticError(msg)


def reduce(p):
    for relation in ring:
        if not p:
            break
        p %= relation
    return p


def import_poly(poly):
    return P.from_dict({(x,y,z,w,max(e,0),max(0,-e),m,j): frac(int(c.numerator),int(c.denominator))
                        for (x,y,z,w,e,m,j),c in poly.items()})


def body(n,side,U,Ub):
    # Q=|1+side*ZU²/2|². Solve 2 Q y' + 3 Q' y = 0 with y(0)=1.
    w,wb = U**2*(a*side),Ub**2*(a*side)
    q1,q2 = w+wb,w*wb
    vals = [one]+[zero]*n
    for j in range(1,n+1):
        z = (2*j+1)*q1*vals[j-1]
        if j>1:
            z += (2*j+2)*q2*vals[j-2]
        vals[j] = -z*frac(1,2*j)
    plus = [one]+[vals[j]+w*vals[j-1] for j in range(1,n+1)]
    bar = [one]+[vals[j]+wb*vals[j-1] for j in range(1,n+1)]
    return plus,bar


def differential(n, defect=None):
    U,Ub = (A+B)*a,(C+D)*a
    V,Vb = i*(B-A)*a,i*(C-D)*a
    H2 = U*Ub
    jj = reduce(i*(U*Vb-Ub*V))
    theta = k-frac(3,4)*jj
    aa,ab = body(n-2,-1,U,Ub)
    ba,bb = body(n-2,1,U,Ub)
    # Tuple of derivatives per order of Z, with Z'/Z in the last slot.
    law = []
    for j in range(n+1):
        F=Fb=G=zero
        if j>=2:
            F = aa[j-2]-ba[j-2]
            Fb = ab[j-2]-bb[j-2]
            G = -frac(3,4)*(aa[j-2]+ab[j-2]+ba[j-2]+bb[j-2])
        if defect == "force":
            F,Fb = -F,-Fb
        gamma = reduce((U*V*Fb+Ub*Vb*F)*frac(1,4))
        psi = theta*H2 if j==2 and defect!="turn" else zero
        du = (V if not j else zero)-gamma*U-a*i*psi*U
        db = (Vb if not j else zero)-gamma*Ub+a*i*psi*Ub
        dv = (-U if not j else zero)+a*H2*Ub*F-a*i*psi*V
        dw = (-Ub if not j else zero)+a*H2*U*Fb+a*i*psi*Vb
        derivatives = [du+i*dv,du-i*dv,db-i*dw,db+i*dw]
        ds = gamma*s + (G+(theta**2 if j==3 else zero))*H2
        derivatives.extend((ds,-t*t*ds,-k*gamma))
        zd = 2*gamma-(H2*s if j==1 else zero)
        law.append(([reduce(x) for x in derivatives],gamma,zd))
    return jj,law


def residual(terms, defect=None, trace=False):
    n = len(terms)-1
    jj,law = differential(n,defect)
    results = [zero for _ in terms]
    for d,pol in enumerate(terms):
        base = import_poly(pol) if d else jj
        if d==2 and defect=="coefficient":
            base += t
        der = [base.derivative(k) for k in range(7)]
        for j in range(n+1-d):
            gradients,gamma,dz = law[j]
            change = (gamma+d*dz)*base
            for x,y in zip(der,gradients):
                if x and y:
                    change += x*y
            results[j+d] += change
        diff = reduce(results[d])
        if trace:
            print("degree",d,"before",len(results[d]),"after",len(diff),flush=True)
        results[d] = zero
        if diff:
            return d
    return None


def value_at(terms,ki,pi):
    L = (1-ki*ki/4).sqrt()
    psi = acb(2,-1)/arb(5).sqrt()
    xi = L*psi
    xip = acb(0,ki/2)*psi
    Lp, Lm = xi+acb(0,1)*xip, xi-acb(0,1)*xip
    env = [Lp,Lm,Lp.conjugate(),Lm.conjugate(),acb(pi/L),acb(pi/L)**(-1),
           acb(3*L*ki/4),acb(0,1)]
    val = acb(0)
    powers = [{} for _ in env]
    for pol in reversed(terms):
        pp = acb(0)
        for (b,c,d,e,m,n,h),v in pol.items():
            w = frac(int(v.numerator),int(v.denominator))
            for i,a in enumerate((b,c,d,e,max(m,0),max(-m,0),n,h)):
                if a not in powers[i]:
                    valpow = acb(1)
                    for _ in range(a):
                        valpow *= env[i]
                    powers[i][a] = valpow
                w *= powers[i][a]
            pp += w
        val = pp+val/(500*L**2)
    verify(val.is_finite(), "nonfinite launch value")
    verify(0 in val.imag, "launch is not real")
    return val.real/L


def overbound(terms,speed):
    """Re-evaluate a looser coefficient bound term by term with Arb."""
    L = arb(500)
    z = arb("1.0002")/L
    lo, hi = arb("0.97")*speed, arb("1.03")*speed
    halfz = z/2

    def tail(j):
        m = max(j-2,0)
        return z**2*halfz**m*((m+1)/(1-halfz) + halfz/(1-halfz)**2)
    N = len(terms)-1
    err = 2*tail(N+1)
    for n,p in enumerate(terms):
        u = N-n+1
        q = tail(u)
        for (b,c,d,e,m,k,_), v in p.items():
            coeff = arb(abs(frac(int(v.numerator),int(v.denominator))))
            size = b+c+d+e
            bound = n*z*hi if u<=1 else arb(0)
            bound += (3*q+(z**3 if u<=3 else 0))*abs(m)/lo
            bound += size*((z**2/2 if u<=2 else 0)+2*q)
            bound += (1+2*n+abs(m)+k)*q
            err += (z**n*coeff*arb("1.00002")**size*
                    (hi if m>=0 else lo)**m*arb("0.00001")**k*bound)
    return err*L/(arb("0.24")*speed*N)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--order",type=int,default=7)
    p.add_argument("--speed",type=int,default=1)
    args = p.parse_args()
    start = monotonic()
    terms = homology.generate(args.order)
    print("order",args.order,"speed",args.speed,flush=True)
    verify(residual(terms,trace=True) is None, "cancellation failed")
    for change in ["force","turn","coefficient"]:
        n = residual(terms[:5],change)
        verify(n is not None,"undetected error "+change)
        print("detected",change,"at",n,flush=True)
    # Evaluate a single narrow interval at its midpoint. The interval
    # iteration with the actual enclosure must intersect the Arb check.
    q,tail = bracket.trap(bracket.majorant(terms),bracket.launch_terms(terms),"p",bracket.Q(args.speed))
    k0 = frac(q[0]+q[1],2*bracket.SCALE)
    k1 = arb(k0,frac(q[1]-q[0],2*bracket.SCALE))
    p0 = arb(args.speed)
    value = value_at(terms,k1,p0)
    wide = overbound(terms,p0)
    data = arb(frac(int(tail.numerator),int(tail.denominator)))
    verify(value.is_finite() and data.is_finite() and wide.is_finite(), "nonfinite error")
    verify(0 in (value+k1+arb(0,data)), "root mismatch")
    verify(wide > data, "wider independent bound")
    # Start again from the proved coarse interval, this time using the
    # Arb realization in the uncollected A,B,bar A,bar B basis.
    current = arb(0,frac(1,200000))
    for _ in range(6):
        current = -value_at(terms,current,p0)+arb(0,wide)
        verify(current.is_finite(), "nonfinite iterate")
    verify(k1.is_finite() and k1 in current, "published result outside the independent ball")
    print("analytic readout",value.str(24),"width check",wide.str(12),
          "from coarse",current.str(25),flush=True)
    print("cross check passed, seconds",round(monotonic()-start,3),flush=True)


if __name__=="__main__":
    main()
