"""Independent finite-path diagnostic. No enclosures are inferred from this file.

The integration uses the *unrotated* physical Jacobi vectors with the elementary
Levi-Civita time change. It does not use the harmonic recursion or its power
series for either force. Only the final readout evaluates the proposed invariant.
"""
from flint import arb as R, acb as C, arb_series as Series, ctx
import argparse
from time import monotonic


def check(b,msg):
    if not b:
        raise ArithmeticError(msg)


def launch(k,p):
    return tuple(map(R,(1,0,0,k/2,300,400,3*p/5,4*p/5,-2+k*k/2,0)))


def vector(U):
    a,b,c,d,X,Y,P,Q,h,t = U
    r = a*a+b*b
    x,y = a*a-b*b,2*a*b

    def pull(u,v):
        z = (u*u+v*v).rsqrt()
        v3 = z*z*z
        return u*v3,v*v3
    m,n = pull(X-x/2,Y-y/2)
    j,k = pull(X+x/2,Y+y/2)
    F,G = m-j,n-k
    return (c,d,(h*a+r*(a*F+b*G))/2,(h*b+r*(a*G-b*F))/2,
            r*P,r*Q,-3*r*(m+j)/2,-3*r*(n+k)/2,
            2*((a*c-b*d)*F+(a*d+b*c)*G),r)


def advance(U,step,N):
    seq = [[q] for q in U]
    for n in range(N):
        rhs = vector([Series(a,n+1) for a in seq])
        for row,time in zip(seq,rhs):
            row.append((time[n]/(n+1)).mid())
    result = []
    for row in seq:
        value = row[-1]
        for c in reversed(row[:-1]):
            value = (value*step+c).mid()
        result.append(value)
    return result


def physical(U):
    a,b,c,d,X,Y,P,Q,h,t=U
    z,w,y,v=C(a,b),C(c,d),C(X,Y),C(P,Q)
    x = z*z
    r = abs(x)
    j = 2*(z.conjugate()*w).imag
    H = (y.conjugate()*v).imag
    K = j/2+2*H/3
    total = h/2+abs(v)**2/3-1/abs(y-x/2)-1/abs(y+x/2)
    err = abs(abs(w)**2-1-h*r/2)
    return t,r,j,abs(y),total,K,err


def motion(k,p,time,step,N):
    ctx.cap = N+1
    U = launch(k,p)
    for _ in range(time*step):
        U = advance(U,R(1)/step,N)
    return U


def peri(U,N,offset=R(0)):
    delta = offset
    for _ in range(8):
        V = advance(U,delta,N)
        a,b,c,d = V[:4]
        rho = a*a+b*b
        A,B = vector([Series([t],1) for t in V])[2:4]
        slope = c*c+d*d+a*A[0]+b*B[0]
        delta = (delta-(a*c+b*d)/slope).mid()
    return delta,advance(U,delta,N)


def conserved(U,start):
    t,r,j,Ry,energy,spin,relation = physical(U)
    return max(abs(energy-start[4]),abs(spin-start[5]),relation)


def elements(U):
    a,b,c,d,X,Y,P,Q,h,t=U
    z,w,y,v=C(a,b),C(c,d),C(X,Y),C(P,Q)
    _,_,j,Ry,_,J,_=physical(U)
    L = (-h/2).sqrt()
    q = (y.conjugate()/Ry).sqrt()
    u,vv = L*q*z,q*w
    A,B = u+C(0,1)*vv,u-C(0,1)*vv
    S = (v*y.conjugate()).real/Ry/L
    K = 3*J*L/2
    return j,L,1/(L*L*Ry),(A,B,A.conjugate(),B.conjugate(),C(S),C(K))


def eval_series(terms,U):
    from flint import fmpq
    j,L,Z,basis = elements(U)
    powers = [dict() for _ in basis]
    change = C(0)
    for p in reversed(terms):
        pp = C(0)
        for ex,c in p.items():
            w = fmpq(int(c.numerator),int(c.denominator))
            for i,n in enumerate(ex[:6]):
                if n not in powers[i]:
                    powers[i][n] = basis[i]**n
                w *= powers[i][n]
            pp += w*C(1-ex[6],ex[6])
        change = pp+change*Z
    check(change.is_finite() and 0 in change.imag,"nonreal invariant")
    return j+change.real/L


def run(args):
    from homology import generate,Q as frac
    from bracket import trap,majorant,launch_terms,SCALE
    start=monotonic()
    ctx.prec=208
    terms = generate(args.order)
    p = R(args.speed)
    q,rem=trap(majorant(terms),launch_terms(terms),"p",frac(args.speed))
    k = R(q[0]+q[1])/(2*SCALE)
    if args.shift:
        k += R(args.shift)
    v = launch(k,p)
    hd = physical(v)
    controls = eval_series(terms,v)
    print("order",args.order,"speed",p.str(7),"k",k.str(27),"correction",controls.str(10),flush=True)
    N=args.poly
    ctx.cap=N+1
    if args.peri:
        left=advance(advance(v,R(1)/2,N),R(1)/2,N)
        d,U=peri(left,N,R(1)/2)
        print("first turn",*(a.str(25) for a in [d+1,*physical(U)[:3]]),"conservation",conserved(U,hd).str(4),flush=True)
    for time in args.times:
        U = motion(k,p,time,2,N)
        W = motion(k,p,time,4,N+6)
        check(all(u.is_finite() for u in U+W),"nonfinite solution")
        discrepancy=max(abs(a-b) for a,b in zip(U,W))
        inv = eval_series(terms,W)
        phys = physical(W)
        err = conserved(W,hd)
        print("sigma",time,"t,r,J,R",*(a.str(13) for a in phys[:4]),
              "integrator diff",discrepancy.str(4),"conservation",err.str(4),
              "invariant drift",(inv-controls).str(5),flush=True)
        check(discrepancy < R("1e-30"),"refinement discrepancy")
        check(err < R("1e-35"),"conservation discrepancy")
        check(abs(inv-controls) < 3*R(rem),"analytical approximation failed in trajectory test")
    print("numerical diagnostics passed, seconds",round(monotonic()-start,3),flush=True)


if __name__ == "__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--times",type=int,nargs="+",default=[1,2,15])
    parser.add_argument("--speed",type=int,default=1)
    parser.add_argument("--order",type=int,default=7)
    parser.add_argument("--poly",type=int,default=41)
    parser.add_argument("--peri",action="store_true")
    parser.add_argument("--shift",default="")
    run(parser.parse_args())
