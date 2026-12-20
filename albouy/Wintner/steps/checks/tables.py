"""Exact, untrusted witness generation for the central progression.
Coefficients from the four-body series, python-flint 0.9.0. Run from here.
"""
from math import lcm, gcd
from functools import reduce
from pathlib import Path
import sys
from eliminate import C,one,zero,t,p,z,m,b,r,sub,expand,fmpq
BASE=None

def qgrid(F,i,j):
    """An integral two-variable numerator in ascending powers with positive denominator."""
    A=F.to_dict()
    assert A and all(all(k in (i,j) or e==0 for k,e in enumerate(x)) for x in A)
    d=lcm(*(int(c.q) for c in A.values()))
    data=[[0] for _ in range(F.degrees()[i]+1)]
    for ks,c in A.items():
        v=data[ks[i]]
        v.extend([0]*(ks[j]+1-len(v)));v[ks[j]]=int(c*d)
    return data,d

def compact(g):
    if isinstance(g,list): return '['+',\n    '.join(map(compact,g))+']' if g and isinstance(g[0],list) else '['+','.join(map(str,g))+']'
    return str(g)

def decl(name,F,i,j,rat=False):
    data,d=qgrid(F,i,j)
    if rat:
        return f'def {name} : Ratio :=\n  ⟨{compact(data)},{d}⟩\n'
    assert d==1
    return f'def {name} : Grid :=\n  {compact(data)}\n'

def lean(file,imports,ns,body):
    s='module\n\n'+''.join('public import EqualStep.'+imp+'\n' for imp in imports.split())
    s+='\n/-! Integer input tables from the exact recurrence. Checked by the consuming proofs. -/\n'
    s+='@[expose] public section\nnamespace EqualStep.Pack.'+ns+'\n\n'
    s+=body.strip()+'\n\nend EqualStep.Pack.'+ns+'\n'
    if BASE is None:
        raise RuntimeError("Run regenerate.py in this folder to compare the seven tables.")
    (BASE/(file+'.lean')).write_text(s, encoding="utf-8")

def slanted():
    D=(t-2)*(85*t-33); N=137*t-189
    def hom(F,k):
        out=zero
        for (i,j,l,h,bg,o),v in F.to_dict().items():
            assert bg==0 and h>=o and k>=j+2*l+o
            out+=v*t**i*p**j*z**l*m**h*N**o*D**(k-j-2*l-o)
        return out
    A={n:hom(F,n-1) for n,F in expand(8,B=one/2).items() if n>=6}
    E=m*t*(t-1)*(2*t-3)*(85*t-33)**3*(t-2)**4
    def pivot(slot,n,c):
        y=A[n].derivative(slot)
        x=-A[n].subs({slot:0})
        assert y==c*E
        l=x/y
        for j in A:
            if j>=n:A[j]=sub(A[j],slot,l,one)
        assert not A[n]
        return l
    p0=pivot(1,6,fmpq(19795,12));z0=pivot(2,7,-fmpq(19795,96))
    factors={8:-fmpq(37,8973964339200),9:fmpq(37,2212333480614297600),10:-fmpq(37,2386134398851356819456000)}
    for n,c in factors.items():
        A[n]=A[n]/(c*E)
    return p0,z0,{n:A[n] for n in factors},factors

def slope():
    p0,z0,g,f=slanted()
    s=decl("pitchLaw",p0,3,0,True)+'\n'+decl("normLaw",z0,3,0,True)
    for n,v in g.items():s+='\n'+decl("row"+str(n),v,3,0)
    lean("InclinedTable","Horner","Inclined",s)
