"""Independent CPU verification of all production modular coefficient vectors."""
import hashlib, ctypes as c, time,sys,json,math
from array import array
from pathlib import Path
lib=c.CDLL('./cert.so')
U=c.c_uint;Ptr=c.POINTER(U)
lib.certify.argtypes=[U,c.c_int,c.c_int,c.c_int,c.c_int,Ptr,Ptr]
lib.certify.restype=c.c_int
def ptr(a):
    return c.cast(a.buffer_info()[0],Ptr)
def main(d):
    p=Path(d)
    g=json.loads((p/'full.json').read_text())
    tables=[]; width=max(g['dr1'],g['dr2'])+1
    bound=2*math.factorial(g['da']+g['db'])
    for name,deg,other in zip(g['pair'],[g['da'],g['db']],[g['db'],g['da']]):
        a=json.loads((p/name).read_text())
        tab=[[0]*width for _ in range(deg+1)]
        for i,j,z,b in a:
            assert z==0 and not tab[j][i] and b
            tab[j][i]=b
        tables+=tab
        bound*=sum(abs(m[3]) for m in a)**other
    n=g['n']
    primes=g['primes']
    assert len(set(primes))==len(primes)==g['crt']+2
    assert bound<math.prod(primes[:-2]) and bound.bit_length()==g['bitcap']
    assert g['bound']<n and g['bound']==g['dr1']*g['db']+g['dr2']*g['da']
    start=time.perf_counter()
    wall=0.0
    sha=hashlib.sha256()
    with (p/'full.bin').open('rb') as stream:
        for j,q in enumerate(primes):
            assert all(q%z for z in range(2,math.isqrt(q)+1))
            raw=array('I',(v%q for row in tables for v in row))
            out=array('I'); out.fromfile(stream,n)
            sha.update(out)
            assert not any(out[g['bound']+1:])
            def check():
                return lib.certify(q,n,g['da'],g['db'],width,ptr(raw),ptr(out))
            t=time.perf_counter();bad=check(); wall+=time.perf_counter()-t
            assert bad==0,(d,j,q,bad)
            if j in (0,1,len(primes)-1):
                out[j]=(out[j]+1)%q
                assert check()==n
            if j%64==0:print(d,j,'of',len(primes),round(wall,2),flush=True)
        assert not stream.read(1)
    assert sha.hexdigest()==g['sha256']
    print('PASS',d,g['pair'],len(primes),'prime grids',n*len(primes),'evaluations',3*n,'altered checks',sha.hexdigest(),'CPU kernel',wall,'total',time.perf_counter()-start,flush=True)
for folder in sys.argv[1:]:main(folder)
