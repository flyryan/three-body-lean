"""Independent finite arithmetic from the certified state enclosure at 67.

Use only fractions and outward decimal intervals. Neither the trajectory
through time 67 nor the analytic estimates are proved by this script.
Pass the published SpaceFlyoutTriple.lean source as the command argument.
"""
from pathlib import Path
import sys
import re
sys.path.insert(0, str(Path(__file__).resolve().parent))
from ephem_check import F, I, Interval, M, dot, norm, minus, PI, require, trig


def input_state(text):
    parts=text.split('def finalBox : Box := ⟨',1)
    row=parts[1].split('⟩',1)[0]
    comps=[F(s) for s in re.findall(r'-?[0-9]+(?:/[1-9][0-9]*)?',row)]
    require(len(comps)==21 and comps[0]==67 and comps[-2:]==[F(1,10000)]*2,'time and radii')
    a,b,c,v,w,z=[list(map(I,comps[i:i+3])) for i in range(1,19,3)]
    def outer(x,y,z):
        return minus(x,[(77*t+85*s)/162 for t,s in zip(y,z,strict=True)])
    x,u,y,t=minus(c,b),minus(z,w),outer(a,b,c),outer(v,w,z)
    e=I('0.0002')
    def length(x):
        return norm(x)+I('-.0002','.0002')
    def inner(x,y):
        m=e*(norm(x)+norm(y)+e)
        return dot(x,y)+Interval(-m.b,m.b)
    r,l,R=length(x),length(u),length(y)
    dotX=inner(x,u)
    d=R-I('12.96')*85/162
    require(d>'50.9' and inner(y,t)/R>'4.94' and length(t)+198/(4*d)<6,'outer departure')
    require(r<'12.96','pair cap')
    J2=r*r*l*l-dotX*dotX
    require(J2>I('1.8')*I('1.8'),'determinant')
    E=l*l/2-162/r
    H=E-36*((1/length(minus(a,b))-1/R)*162/85+(1/length(minus(a,c))-1/R)*162/77)
    print('initial r, |x cross u|, E, H:',r,J2.sqrt(),E,H)
    E.subset('-12.722','-12.721')
    H.subset('-12.721','-12.7197')
    p=(-2*E).sqrt()*dotX/162
    q=1+2*E*r/162
    p.subset('-.22894','-.22874')
    q.subset('-.97168','-.97144')
    return p,q


def estimates():
    a,L,d,v,mu=36,I('12.96'),I('50.9'),4,162
    W=2*a*(mu*L/2).sqrt()
    def P(z): return z/(2*v*d*d)
    require(I('-12.721')+P(W)<-mu/L and 1+P(3*a*L*L/2)<'1.8','tidal reserves')
    require(I('4.94')*I('4.94')>v*v+396/d,'speed')
    require(9070>a*6*L*L/v,'energy weight')
    H=I('-12.721','-12.7197')
    freq=-2*(H+I(-9070,9070)/(d*d*d))
    freq.subset('25.30','25.58')
    sq=I('25.30','25.58')
    (sq*sq.sqrt()/162).subset('.7855','.7987')
    f=W*L/(2*mu)+2*a*I('5.1')*L*L/mu
    h=2*L*W/mu
    require(P(f)<'0.023' and P(f+h)<'0.041' and P(2*f+h)<'0.064','error budgets')
    print('lambda^2, mean and component fees:',freq,P(2*f+h),P(f+h))


def window(p,q,t):
    N=I('.7921')
    m=N*(t-67)
    k=(m.b*10**8)//(628318530*M)
    goal=m-k*2*PI
    width=I('.0066')*(t-67)+I('.064')
    goal=goal+Interval(-width.b,width.b)
    stack=[(-4*M,10*M,0)]
    (goal-p+I(-1,1)).subset(-4,10)
    out=[]
    while stack:
        a,b,n=stack.pop()
        s,c=trig(a,b)
        z=Interval(a,b)-p*c-q*s+p
        if z<goal or goal<z:continue
        if n<15:
            m=(a+b)//2
            stack.extend(((a,m,n+1),(m,b,n+1)))
        else:
            out.append(162*(1-q*c+p*s+I('-.041','.041'))/I('25.30','25.58'))
    require(out,'empty window')
    return Interval(min(x.a for x in out),max(x.b for x in out))


def stations(p,q):
    N=I('.7921')
    mid=[67+((i+1)*PI-I('.231326')-I('.22884'))/N for i in range(33)]
    limits=[I(67)]+[t-PI/(2*N) for t in mid[1:]]+[I(200)]
    d=I('-.231326')
    s,c=trig(d.a,d.b)
    (p*c+q*s).subset('-.00021','.00021')
    (q*c-p*s+I('.998')).subset('-.0004','.0004')
    for i,t in enumerate(mid):
        a,b=limits[i:i+2]
        require(N*(a-t)<'-1.57' and N*(b-t)>'1.57','endpoints')
        for u in (a,b):
            x=N*(u-t)
            err=I('.0066')*(u-67)+I('.024')
            require(err<'.905','phase budget')
            (x+Interval(-err.b,err.b)).subset('-3.045','3.045')
    h=I('.05')
    s,c=trig(h.a,h.b)
    require(I('.998')*s>'.042' and I('.998')*c-I('.042')>'.954','zero isolation')
    require((I('.905')+h)/N<'1.21','timing')
    require(162*I('.046')/I('25.30')<'.295' and 162*I('1.954')/I('25.58')>'12.37','radii')
    print('33 windows, including clipped endpoints. First and last prediction:',mid[0],mid[32])


if __name__=='__main__':
    p,q=input_state(Path(sys.argv[1]).read_text())
    estimates()
    stations(p,q)
    for date,above,below in [('98.15','12.32',18),('100','9.4',18),('102.11',-2,'5.1'),
                             ('193.34','11.69',18),('197.30',-2,'8.7'),('200',9,18)]:
        r=window(p,q,F(date))
        print('date',date,'r',r)
        r.subset(above,below)
    print('PASS exact state arithmetic, all six readings and 33 windows.')
