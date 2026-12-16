"""External numerical audit of the two scalar observations in Shuttle.mixed_example.

Run with Python 3.12 and python-flint 0.9.0. Nothing in the Lean proof
depends on this calculation. The launch is collinear. Reflect and exchange
the outer labels for the negative-time run. The left spectator is A. The
approaching pair is BC with r = C-B = x**2. R measures the distance from
A to the BC centroid. The independent variable has dt/ds = r. w = dx/ds,
h is the specific BC energy, v = dR/dt, i = 1/(B-A), j = 1/(C-A).
The polynomial system follows from Newton and 2*w**2 = b+c+h*x**2.
Its crossing of x=0 is regular. The time orientation is reversed back
before computing the odd observation.

Each panel uses a strict Picard enclosure on its entire time slab. Jets on
that slab enclose the Lagrange remainder. The last panel brackets x=0 by
signs and has w<0. Interval Newton contracts the bracket. The finite
difference diagnostics then use two-sided samples on the same panel.
"""
from flint import arb as R, arb_series as P, ctx

def check(ok, message):
    if not ok:
        raise ArithmeticError(message)

def field(m, z):
    a, b, c = m
    x,w,h,r,v,i,j,t = z
    u, g, l = x*x, x*w, b+c
    d = a*(i*i-j*j)
    return (w, x*(h+u*d)/2, 2*g*d, u*v,
            -u*(a+l)/l*(b*i*i+c*j*j),
            -i*i*(u*v-2*c*g/l), -j*j*(u*v+2*b*g/l), u)

def tube(m, z, step):
    dt = R(0).union(step)
    pad = R(0, R(2)**(-ctx.prec//2))
    inflate = R(1,R(1)/8)
    box = z
    for _ in range(40):
        test = tuple(y+dt*v for y,v in zip(z,field(m,box)))
        if all(u.contains_interior(v) for u,v in zip(box,test)):
            return box
        box = tuple(y+(v-y)*inflate+pad for y,v in zip(z,test))
    raise ArithmeticError("failed Picard enclosure")

def coefficients(m,z,n):
    a,b,c = m
    k = b+c
    z = tuple([y] for y in z)
    x,w,h,r,v,i,j,t = z
    x2,xw,i2,j2,d,x2v,f,q,bi,cj = ([] for _ in range(10))
    for l in range(n):
        def conv(A,B):
            return sum((A[l-p]*B[p] for p in range(l+1)),R(0))
        x2.append(conv(x,x))
        xw.append(conv(x,w))
        i2.append(conv(i,i))
        j2.append(conv(j,j))
        d.append(a*(i2[l]-j2[l]))
        x2v.append(conv(x2,v))
        f.append(h[l]+conv(x2,d))
        q.append((a+k)*(b*i2[l]+c*j2[l])/k)
        bi.append(x2v[l]-2*c*xw[l]/k)
        cj.append(x2v[l]+2*b*xw[l]/k)
        u = l+1
        x.append(w[l]/u)
        w.append(conv(x,f)/(2*u))
        h.append(2*conv(xw,d)/u)
        r.append(x2v[l]/u)
        v.append(-conv(x2,q)/u)
        i.append(-conv(i2,bi)/u)
        j.append(-conv(j2,cj)/u)
        t.append(x2[l]/u)
    return z

def panel(m, z, step, degree):
    box = tube(m,z,step)
    check(box[1]<0 and box[3]>0 and box[5]>0 and box[6]>0,"axis or orientation")
    rows = coefficients(m,z,degree-1)
    for row, rem in zip(rows,coefficients(m,box,degree)):
        row.append(rem[-1])
    return box, rows

def evaluate(rows, u):
    def horner(row):
        y = row[-1]
        for c in reversed(row[:-1]):
            y = y*u+c
        return y
    return tuple(horner(row) for row in rows)

def invariants(m,z,energy):
    a,b,c = m
    x,w,h,r,v,i,j,t = z
    k = b+c
    mu, nu = b*c/k, a*k/(a+k)
    check((2*w*w-k-x*x*h).contains(0),"binary identity")
    check((i*(r-c/k*x*x)).contains(1),"left distance")
    check((j*(r+b/k*x*x)).contains(1),"right distance")
    check((mu*h+nu*v*v/2-a*(b*i+c*j)-energy).contains(0),"energy")

def locate(sign, degree=78, subdivisions=1024):
    a,b,c = m = tuple(map(R,(32,8,1) if sign==1 else (1,8,32)))
    gap = R(1 if sign==1 else 2)
    k = b+c
    x = gap.sqrt()
    energy = R(1320000)/41-R(440)/3
    z = (x,-50*x,5000-k/gap,3-b*gap/k,100*b/k,1/(3-gap),R(1)/3,R(0))
    step = R(1)/subdivisions
    for count in range(1,subdivisions+1):
        invariants(m,z,energy)
        box, rows = panel(m,z,step,degree)
        end = evaluate(rows,step)
        if end[0]<0:
            check(z[0]>0,"contact sign at start")
            break
        check(end[0]>0,"contact sign at end")
        z = end
    else:
        raise ArithmeticError("missing contact")
    root = R(0).union(step)
    for _ in range(64):
        mid = root.mid()
        nxt = root.intersection(mid-evaluate(rows[:1],mid)[0]/box[1])
        if nxt.rad() >= root.rad()*R('0.8'):
            break
        root = nxt
    check(root>0 and root<step,"root inside panel")
    endpoint = evaluate(rows,root)
    invariants(m,endpoint,energy)
    check(endpoint[0].contains(0),"contact enclosed")
    print("sign",sign,"panels",count,"accuracy bits",endpoint[7].rel_accuracy_bits(),
          "time",(sign*endpoint[7]).str(32))
    return m, energy, rows, root, endpoint, step

def decode(gap_jet, clock_jet, dilation_jet, orientation):
    """Extract five measurements using only the clock and barycentric dilation.

    The time and dilation jets use regularized time in the current orientation.
    x^2 = dt/ds. The gap_jet cross-check can be omitted without changing
    any output. No mass, potential, acceleration or energy enters the formulas.
    """
    # W = (t(s)-t(0))/s^3, V = s^2 * sensor(t(s)).
    # The physical orientation matters only for odd terms.
    W = P(clock_jet[3:])
    speed = P([(i+3)*w for i,w in enumerate(clock_jet[3:])])
    for j in range(7):
        check((P(gap_jet[1:])**2)[j].overlaps(speed[j]), "clock rate")
    V = P(dilation_jet).derivative()/speed
    def zeros(ser, first, end, label):
        check(all(ser[k].contains(0) for k in range(first,end)),label)
    J = W**2 * V**3
    eta = J[0]
    check(eta > 0,"positive strength")
    zeros(J,1,2,"no linear residue")
    beta = J[2]*V[0]/(3*eta)
    H = V-P([0,0,beta])
    B = (W**2 * H**3/eta-1)*H**2
    zeros(B,0,4,"finite centered limit")
    delta = B[4]
    gamma = orientation*B[5]/(3*W[0]*H[0])
    zeta = (B[6] - 3*orientation*gamma*(W*H)[1])*H[0]
    return eta,beta,delta,gamma,zeta

def readout(m,z,sign):
    x,w,h,r,v,i,j,t=z
    check(x.contains(0),"missing contact")
    x,w,h,r,v,i,j,t = coefficients(m,(R(0),w,h,r,v,i,j,R(0)),12)
    a,b,c=m
    D=2*(b*c/(b+c))*P(x)*P(w) + (a*(b+c)/(a+b+c))*P(r)*P(v)
    return decode(x,t,list(D),sign)

def inspect(sign,degree=158,subdivisions=2048):
    m,energy,rows,root,z,step = locate(sign,degree,subdivisions)
    a,b,c=m
    k=b+c
    mu,nu=b*c/k,a*k/(a+k)
    x,w,h,r,v,i,j,t=z
    I0=nu*r*r
    D0=sign*nu*r*v
    U0=a*k/r
    h0=mu*h
    eta=2*(b*c)**3/(9*k)
    beta=2*energy+U0-h0/5
    even=R(6)/35*h0*h0
    odd=-U0*D0/I0
    tidal=2*a/r**3
    third=6*eta*tidal-4*h0**3/75
    check((10*I0*beta-D0**2 - (18*energy*I0+8*U0*I0)).contains(0),"zero spin diagnostic")
    decoded=readout(m,z,sign)
    for measured,expected in zip(decoded,(eta,beta,even,odd,third)):
        check(measured.overlaps(expected) and measured.rel_accuracy_bits() >= 300, "coefficient check")
    cm=(decoded[4]+4*h0**3/75)/(6*decoded[0])
    check(cm.overlaps(tidal) and cm.rel_accuracy_bits() >= 275, "tidal isolation")
    check(not decoded[3].overlaps(-odd) and not decoded[4].overlaps(-4*h0**3/75)
          and not decoded[0].overlaps(2*(a*b)**3/(9*(a+b))), "negative controls")
    print("Taylor limit overlap, minimum accurate bits",min(y.rel_accuracy_bits() for y in decoded),
          "tidal bits",cm.rel_accuracy_bits())
    print("I, D, H, exterior",*(q.str(13,radius=True) for q in (I0,D0,h0,U0)))
    print("limiting residue, finite, even, odd, third",*(q.str(13,radius=True)
          for q in (eta,beta,even,odd,third)))
    for n in (17,23,29,35,41):
        samples=[]
        for side in (-1,1):
            arg = root + side*R(2)**(-n)
            check(arg>0 and arg<step,"off-panel")
            state = evaluate(rows,arg)
            invariants(m,state,energy)
            x,w,h,r,v,i,j,tt=state
            dx,dw,dh,dr,dv,di,dj,dt = field(m,state)
            u=sign*(tt-t)
            check(u*sign*side>0 and x*side<0,"ordered physical time")
            # D=I'/2, so S is its derivative using the physical clock.
            S=(2*mu*(dx*w+x*dw)+nu*(dr*v+r*dv))/dt
            check((S-(2*energy+b*c/(x*x)+a*(b*i+c*j))).contains(0),"Lagrange-Jacobi")
            strength=u**2*S**3
            intercept=(strength-eta)*S/(3*eta)
            value=(u**2*(S-beta)**3/eta-1)*(S-beta)**2
            rate=(value-even)/(3*u*(S-beta))
            third_sample=(value-even-3*odd*u*(S-beta))*(S-beta)
            samples.append((strength,intercept,value,rate,third_sample))
        err=lambda sample:[abs(1-x/y) for x,y in zip(sample,(eta,beta,even,odd,third))]
        avg=tuple((a+b)/2 for a,b in zip(*samples))
        direction = (avg[-1]+4*h0**3/75)/(6*eta)
        rawerr = [a0.max(a1) for a0,a1 in zip(*map(err,samples))]
        print("offset",n,"maximum single-sided relative errors",*(q.str(3) for q in rawerr))
        ae=[*err(avg),abs(1-direction/tidal)]
        print("offset",n,"averaged relative errors and tidal error",*(q.str(3) for q in ae))
        if n==41:
            check(all(y < R("1e-5") for y in rawerr), "single-sided sample errors")
            check(all(y < R("1e-13") for y in ae), "symmetric sample errors")
    return z

if __name__ == "__main__":
    ctx.prec = 800
    ctx.cap = 12
    for sign in (1,-1):
        z = inspect(sign)
        q = locate(sign, 152, 2304)[4]
        check(all(x.overlaps(y) for x, y in zip(z, q)), 'remeshed trajectory')
