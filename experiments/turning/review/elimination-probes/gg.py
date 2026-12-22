"""Content-free exact gcd and its multiplicities."""
from flint import ctx, fmpz, fmpz_poly as Poly
from pathlib import Path
import sys, hashlib, time, resource
ctx.threads=1
resource.setrlimit(resource.RLIMIT_AS,(8<<30,8<<30))
base=time.monotonic()
def read(path):
    return Poly([int(y,16) for y in open(path)])
def write(path,p):
    b=('\n'.join(hex(int(c)) for c in p)+'\n').encode('ascii')
    Path(path).write_bytes(b)
    print('saved',path,len(b),hashlib.sha256(b).hexdigest(),flush=True)
def info(p):
    x=[(c>0) for c in p if c]
    return (p.degree(),max(abs(int(a)).bit_length() for a in p),sum(u!=v for u,v in zip(x,x[1:])))
def mark(*z):print(round(time.monotonic()-base,2),*z,flush=True)
if __name__=='__main__':
    a,b=[read(x) for x in sys.argv[1:3]]
    mark('degree',info(a),info(b))
    g=a.gcd(b)
    mark('gcd',info(g))
    write('common.hex',g)
    assert a%g==0 and b%g==0
    mark('both divisions exact')
    c,facs=g.factor_squarefree()
    for p,n in facs:
        mark('multiplicity',n,info(p))
        write(f'mult{n}.hex',p)
