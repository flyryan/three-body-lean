"""Rotate h=t*z, eliminate z without dividing by a leading coefficient."""
import json,sys,time
from pathlib import Path
from flint import fmpz_mpoly_ctx,fmpq_mpoly_ctx,fmpq
Q=fmpq_mpoly_ctx.get(['r','v','z'])
B=fmpz_mpoly_ctx.get(['r','v','z'])
r,v,z=B.gens()
o=r*0
def Zpoly(key):
    terms=json.load(open(key+'.json'))[0]
    shift=min(j+l for i,j,l,a,b in terms)
    assert all((j+l-shift)%2==0 for i,j,l,a,b in terms)
    num=Q.from_dict({(i,(j+l-shift)//2,l):fmpq(a,b) for i,j,l,a,b in terms})
    print('shift',key,shift,flush=True)
    return B.from_dict({k:int(c) for k,c in (num*__import__('math').lcm(*(b for i,j,l,a,b in terms))).to_dict().items()})
def fmt(p):
    return str([tuple(map(int,p.degrees())),len(p),max(abs(int(x)).bit_length() for x in p.to_dict().values())])
def store(key,p):
    Path('rot-'+key+'.json').write_text(json.dumps([[int(i),int(j),int(k),int(x)] for (i,j,k),x in p.to_dict().items()],separators=(',',':')))
def load(key):
    return B.from_dict({(i,j,k):x for i,j,k,x in json.load(open('rot-'+key+'.json'))})
def dump(key,g,mode='factor'):
    print(key,'raw',fmt(g),time.time(),flush=True)
    store(key,g)
    if mode=='fast':return
    t=time.monotonic()
    fac=g.factor() if mode=='factor' else g.factor_squarefree()
    for i,(p,a) in enumerate(fac[1]):
        print(key,i,fmt(p),a,str(p)[:200] if len(p)<35 else '-',flush=True)
        store(key+'-'+str(i),p)
    print(key,'time',time.monotonic()-t,flush=True)
if __name__=='__main__':
    q=Zpoly('G')
    print('root bounds',fmt(q),flush=True)
    for key in sys.argv[1:]:
        p=Zpoly(key)
        dump(key,q.resultant(p,2))
