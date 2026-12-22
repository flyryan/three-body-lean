"""Recover each residue over Q from rational particle impulses on the signed conic.
No use of the reduced two-mode expression to generate the samples.
"""
from fractions import Fraction as Q
from math import comb
from itertools import product

def kicks(m, g, d, seq):
    a, b, c = [Q(0)] * 3
    i, j, k = [g * x / y**3 for x, y in zip(seq, (d, d, Q(2)))]
    a = -m[1]*i-m[2]*k
    b =  m[0]*i-m[2]*j
    c =  m[0]*k+m[1]*j
    return (b-a, c-b, c-a)

def impulse(w, h, d, a, b, g, e, f, change):
    s, r = (w-1/w)/2, (w+1/w)/2
    t, R = (s, s, s-h), (r, r, s-h)
    v = ((1,h),(1,-h),(2,0))
    y = ((-h,1),(-h,-1),(0,0))
    X = [(T*x+y1,T*z+y2) for (x,z),(y1,y2),T in zip(v,y,t)]
    m = (a,b,a)
    S = [1/(x*(x+z)) for x,z in zip(R,t)]
    U = []
    for i in (0, 1):
        U.append(kicks(m, g, d, [V[i]/u+Y[i]*j for V,Y,u,j in zip(v,y,R,S)]))
    n = (e+f,e-f,2*e)
    dn = kicks(m, g, d, [x*z for x,z in zip(n,S)])
    inp = []
    for i in range(3):
        x0,x1 = X[i]
        v0,v1 = v[i]
        length = v0**2+v1**2
        assert x0**2+x1**2==R[i]**2*length
        dt = (v0*U[0][i]+v1*U[1][i])/length
        dr = (x0*U[0][i]+x1*U[1][i])/(R[i]*length)
        ds = -S[i]**2*((2*R[i]+t[i])*dr+R[i]*dt)
        inp.append(n[i]*ds+(0 if i==2 and change else dn[i]*S[i]))
    x,y,_ = kicks(m,g,d,inp)
    return a*e*(x-y)-a*b/(2*a+b)*h*h*f*(x+y)

def mul(x,y):
    p = [Q(0)]*(len(x)+len(y)-1)
    for i,xi in enumerate(x):
        for j,yj in enumerate(y):
            p[i+j] += xi*yj
    return p

def ev(p,x):
    y = Q(0)
    for c in reversed(p):
        y = y*x+c
    return y

def shift(p,x):
    return [sum(p[j]*comb(j,i)*x**(j-i) for j in range(i,len(p))) for i in range(len(p))]

def extract(h,d,a,b,e,f,change=False):
    g = Q(8)
    den = [1]
    for _ in range(4):
        den = mul(mul(den,[1,0,1]),[-1,-2*h,1])
    num, basis = [Q(0)]*17, [Q(1)]
    for i in range(2,28):
        w=Q(i)
        if ev(den,w)==0:
            continue
        target=ev(den,w)*impulse(w,h,d,a,b,g,e,f,change)
        delta=target-ev(num,w)
        if len(basis)>len(num):
            assert delta==0
            continue
        c=delta/ev(basis,w)
        for j,x in enumerate(basis):
            num[j]+=c*x
        basis=mul(basis,[-w,1])
    nu, de=mul(num,[1,0,1]),mul(den,[0,0,2])
    out=[]
    for r in (d,-d):
        loc, pol=shift(nu,h+r),shift(de,h+r)
        assert not any(pol[:4]) and pol[4]
        for i in range(4):
            loc[i]=(loc[i]-sum(loc[j]*pol[4+i-j] for j in range(i)))/pol[4]
        out.append(loc[3])
    return out

def run():
    cases = 0
    altered = 0
    for k, v, b, sign in [(Q(4),Q(3),Q(16),1),(Q(24,71),Q(73,71),Q(1),-1)]:
        h, d = sign*(k-1/k)/2, (k+1/k)/2
        a = b*(h*v-1)/2
        assert d*d==1+h*h and d*d!=4 and a>0 and h>0 and v*v==1+k*k/2
        for delta,(e,f) in product((0,Q(1,2**70),Q(-1,2**70)),((1,1),(1,0),(0,1),(2,-3))):
            A = a+delta
            x,y = extract(h,d,A,b,e,f)
            cases += 1
            if e*f:
                assert ((x==0)==(sign==1 and delta==0))
                assert ((y==0)==(sign==-1 and delta==0))
                assert (d+h)**2*x+(h-d)**2*y==64*A*A*b*b*e*f*h**3/((2*A+b)*d**5)
                fake=extract(h,d,A,b,e,f,True)
                assert fake != [x,y]
                altered+=1
                if delta==0 and (e,f)==(1,1):
                    print('a b h d and residues',a,b,h,d,x,y)
            else:
                assert (x,y)==(0,0)
    print('PASS',2*cases,'exact rational residues including both individual failures,',
          altered,'changed feedback terms exposed')
if __name__=='__main__':
    run()
