"""Integer polynomial witnesses for the order-eight half-shear test.
The generator is untrusted. Each polynomial identity is checked independently in Lean.
"""
from pathlib import Path
from math import comb,gcd,lcm
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent/'review'/'mirror-site-probes'))
from positive import Q, jet, unpack, r,e,r0,e0,unit,o,fmpq
from coherent import physical
U=r**8+10*r**7+42*r**6+100*r**5+157*r**4+183*r**3+164*r**2+96*r+24
V=6*r**5+30*r**4+57*r**3+54*r**2+28*r+7
Omega=r**8+8*r**7+26*r**6+44*r**5+41*r**4+20*r**3+6*r**2+4*r+1
L=r**4+8*r**3+25*r**2+34*r+17
M=2+5*r+4*r**2-r**3-2*r**4-r**5
D=r**2*e**2*U-V
N=(r+2)*Omega*D
B=r*(r+1)*(r+2)*(r**2+3*r+3)*(10*r**5+60*r**4+145*r**3+176*r**2+112*r+32)
names=['n','k','s43','s29','s31','s23','s59','s113','s97','s37','s41','s47']
weight=dict(zip(names,[(1,0)]*2+[(1,1)]*3+[(1,2)]*3+[(2,1)]+[(0,j) for j in range(1,4)]))
def clear(v):
    assert v.d==unit and all(int(x.q)==1 for x in v.n.to_dict().values())
    return v.n
def generate():
    v=physical()
    moments={x:clear(v[x]*N**p*B**q) for x,(p,q) in weight.items()}
    pp,w,g,last=jet.eliminated()
    W=unpack(v,w)
    G=unpack(v,g)
    C,F,A=[1200*z*N**j*B**(2-j) for j,z in enumerate(W)]
    d,j,y,k=[1512000*z*N**i*B**(3-i) for i,z in enumerate(G)]
    aux={'wc':C,'wb':F,'wa':A,'gd':d,'gj':j,'gf':y,'gk':k}
    for x in aux.values():clear(x)
    tests={'negConst':-C,'disc':4*A*C-F*F,'linear':6*r*N*C-B*F,'endValue':-(6*r*N)**2*C+6*r*N*B*F-B**2*A,
     'slope':F,'quad':-y,'one':j,'zero':-d,'lead':-(B**3*k+6*r*N*B**2*y+(6*r*N)**2*B*j+(6*r*N)**3*d)}
    return moments,aux,{a:clear(z) for a,z in tests.items()}

# express P on r in [a/b,c/d], homogeneous weights z=br-a, t=c-dr.
def decompose(P,a,b,c,d,small):
    t=int(P.degrees()[1])
    assert not t%2
    q=r0+2 if small else r0
    k=t//2
    U=[o]*(k+1)
    # multiply by q^t and expand using e² q² = v in the small range,
    # e² q² = v + 1 in the large range.
    for (i,j),val in P.to_dict().items():
        i,j=int(i),int(j)
        assert j%2==0
        u=r0**i*q**(t-j)*val
        if small:
            for p in range(j//2,k+1):U[p]+=u*comb(k-j//2,p-j//2)
        else:
            for p in range(j//2+1):U[p]+=u*comb(j//2,p)
    out=[]
    for f in U:
        m=0
        while f and not f%M.n:
            f=f/M.n
            m+=1
        n=int(f.degrees()[0]) if f else 0
        # r=(cz+at)/(dz+bt), dz+bt=bc-ad
        W=sum((h*(c*r0+a)**int(i)*(d*r0+b)**(n-int(i)) for (i,j),h in f.to_dict().items()),o)
        Z=[0]*(n+1)
        for (i,j),x in W.to_dict().items():
            assert j==0 and int(x.q)==1
            Z[int(i)]=int(x)
        out.append((m,Z))
    den=b*c-a*d
    n=max(len(w)-1 for m,w in out)
    out=[(m,[x*den**(n+1-len(w)) for x in w]) for m,w in out]
    fac=gcd(den**n,*(x for m,w in out for x in w))
    out=[(m,[x//fac for x in w]) for m,w in out]
    scale=den**n//fac
    x=b*r0-a
    y=c-d*r0
    v=q**2*e0**2-(0 if small else 1)
    w=1-v if small else unit
    actual=sum(M.n**m*sum(l*x**i*y**(len(T)-1-i) for i,l in enumerate(T))*v**j*w**(k-j) for j,(m,T) in enumerate(out))
    assert P*scale*q**t==actual
    return out,scale,t

def catalogue():
    _,_,tests=generate()
    for name,v in tests.items():
        if name in ('negConst','disc'):
            yield 'large'+name,name,v,0,1,3,2,False
            yield 'middle'+name,name,v,3,7,3,2,True
        if name!='disc':yield 'low'+name,name,v,0,1,3,7,True
def inspect():
    for title,name,v,a,b,c,d,small in catalogue():
        rows,k,t=decompose(v,a,b,c,d,small)
        print(title,k,t,[(m,len(z),sum(l<0 for l in z),max(abs(x).bit_length() for x in z)) for m,z in rows],flush=True)
from textwrap import wrap

def head(mod):
    return ('module\n\npublic import LineSeal.'+mod+'\n\n'
    '@[expose] public section\nnamespace LineSeal\nnoncomputable section\nopen Pair\n\n'
    'set_option maxRecDepth 6500\nset_option maxHeartbeats 6500000\n\n')

def tail():return '\nend\n\nend LineSeal\n'

def pname(k):
    return 'x'+(k[1:] if k.startswith('s') else k)
def deg(u,n):return u if n==1 else f'{u}^{n}'
def string(val):
    return '\n  '.join(wrap(val,105,break_on_hyphens=False,break_long_words=False))

def uniform(z):
    x=clear(z)
    buf=[]
    for (i,j),c in sorted(x.to_dict().items(),reverse=False):
        i,j=int(i),int(j)
        vs=([deg('site',i)] if i else [])+([deg('tilt',j)] if j else [])
        buf.append((' - ' if c<0 else ' + ')+'*'.join(([str(abs(int(c)))] if abs(int(c))!=1 or not vs else [])+vs))
    return ''.join(buf).removeprefix(' + ').replace(' - ','-',1) if buf[0].startswith(' -') else ''.join(buf).removeprefix(' + ')

def intlist(Z):
    return '['+', '.join(str(i) for i in Z)+']'

def std(moments):
    out=head("Witness")+"/- Cleared edge readings. Each row is a polynomial in the site ratio.\nThe outer list is in increasing powers of the direction. -/\n\n"
    for name,z in [('sizeU',U),('sizeV',V),('omega',Omega),('level',L)]:
        out+=f'def {name} : Pair :=\n  {string(uniform(z))}\n'
    out+='''def gate : Pair := site^2*tilt^2*sizeU-sizeV
def normN : Pair := (site+2)*omega*gate
def coeffQ : Pair := 32+112*site+176*site^2+145*site^3+60*site^4+10*site^5
def stepB : Pair := site*(site+1)*(site+2)*(site^2+3*site+3)*coeffQ

'''
    for k,F in moments.items():
        nr,ne=map(int,F.degrees())
        rows=[[0]*(nr+1) for i in range(ne+1)]
        for (i,j),c in F.to_dict().items():
            rows[int(j)][int(i)]=int(c)
        for row in rows:
            while row and row[-1]==0: row.pop()
        out+=f'def {pname(k)} : Pair := columns [\n  '+',\n  '.join(string(intlist(row)) for row in rows)+']\n\n'
    return out.strip()+'\n'+tail()

def normalized(E,hi,scale):
    terms=[]
    for xp,c in sorted(E.to_dict().items()):
        if xp[0]!=hi:continue
        ix,iy=hi,len(E.degrees()) # overwritten below
        iy=int(E.degrees()[0])-hi
        v=c*scale
        assert int(v.q)==1
        w=[str(abs(int(v)))]
        for x,t in zip(jet.base[1:],xp[1:]):
            if not t or x=='l':continue
            t=int(t)
            i,j=weight[x]
            ix-=t*i
            iy-=t*j
            w.append(deg(pname(x),t))
        assert ix>=0 and iy>=0
        if ix:w.append(deg('normN',ix))
        if iy:w.append(deg('stepB',iy))
        terms.append((' - ' if v<0 else ' + ')+'*'.join(w))
    return ''.join(terms).removeprefix(' + ').replace(' - ','-',1) if terms[0].startswith(' -') else ''.join(terms).removeprefix(' + ')

def patterns():
    out=head('Data')
    out+='/- Positive integer scales of the three width and four eighth-row coefficients. -/\n'
    for v,cs,scale in zip(jet.eliminated()[1:3],[['wc','wb','wa'],['gd','gj','gf','gk']],[1200,1512000]):
        for i,name in enumerate(cs):
            s=normalized(v,i,scale)
            out+=f'def {name} : Pair :=\n  {string(s)}\n\n'
    out+='''
def negConst : Pair := -wc
def disc : Pair := 4*wa*wc-wb^2
def linear : Pair := 6*site*normN*wc-stepB*wb
def endValue : Pair := -(6*site*normN)^2*wc+6*site*normN*stepB*wb-stepB^2*wa
def slope : Pair := wb
def quad : Pair := -gf
def unitTerm : Pair := gj
def freeTerm : Pair := -gd
def lead : Pair :=
  -(stepB^3*gk+6*site*normN*stepB^2*gf+(6*site*normN)^2*stepB*gj+(6*site*normN)^3*gd)
'''
    return out+tail()

def cert(title,name,v,a,b,c,d,small):
    data,k,t=decompose(v,a,b,c,d,small)
    assert all(x>=0 for m,w in data for x in w)
    assert any(any(w if not a else w[:1]) for m,w in data)
    name={'zero':'freeTerm','one':'unitTerm'}.get(name,name)
    zone='core' if a else 'tip' if small else 'wide'
    fn=zone+name[0].upper()+name[1:]
    out=head('Forms')
    out+='private def table : Table := [\n  '+',\n  '.join(string(f'({m}, '+intlist(w)+')') for m,w in data)+']\n\n'
    out+=f'''private theorem proof : {zone}.verify {name} {k} {t} table := by
  decide +kernel

theorem Inside.{fn} {{r e : ℝ}} (h : Inside r e {zone}) :
    0 < Pair.read r e {name} :=
  h.test proof
'''
    return fn[0].upper()+fn[1:],out+tail()

def make():
    yield "Data",std(generate()[0])
    yield "Forms",patterns()
    for z in catalogue():yield cert(*z)

def main():
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument('--check',action='store_true')
    p.add_argument('--inspect',action='store_true')
    a=p.parse_args()
    if a.inspect:return inspect()
    folder=Path(__file__).resolve().parent/'LineSeal'
    for mod,s in make():
        f=folder/(mod+'.lean')
        if a.check:assert f.read_bytes()==s.encode()
        else:f.write_text(s)
        print(mod,len(s))
if __name__=="__main__":main()
