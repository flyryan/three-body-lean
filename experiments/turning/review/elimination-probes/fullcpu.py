"""Collect enough moduli to reconstruct all coefficients. Keep two outside the reconstruction."""
from project import *
def main(pair,batch=16):
    p=Plan(pair)
    plan=p.primes((p.cap.bit_length()+28)//29+6)
    machine=prod(plan)
    while machine//plan[-1]>p.cap:
        machine//=plan.pop()
    assert machine>p.cap and machine//plan[-1]<=p.cap
    extra=list(p.root)[len(plan):len(plan)+2]
    assert len(extra)==2
    primes=plan+extra
    meta=dict(p.info,crt=len(plan),primes=primes,modulus=machine.bit_length(),extra=extra)
    print({k:v for k,v in meta.items() if k!='primes'},flush=True)
    Path("Run.cu").write_bytes(p.src)
    subprocess.run(["g++","-x","c++","-O3","-fPIC","-march=native","-fopenmp","-shared","-std=c++17","Run.cu","-o","Run.so"],check=True)
    cpu=c.CDLL("./Run.so")
    def ptr(s):return c.c_void_p(s.buffer_info()[0])
    meta['checks']=[]
    with open('full.bin','xb') as stream:
        for i in range(0,len(primes),batch):
            ps=primes[i:i+batch]
            n=p.n*len(ps)
            coeff,params=p.prepare(ps)
            host=array('I',[0])*n
            data=array('I',[0])*(n*p.m)
            b,x,f,r=map(ptr,(coeff,params,data,host))
            cpu.fillgrid(b,f,n*p.m)
            for d in reversed(range(p.steps)):cpu.forward(x,f,n*p.m//2,d)
            cpu.resultants(x,f,r,n)
            for d in range(p.steps):cpu.inverse(x,r,n//2,d)
            meta['checks']+=p.test(ps,host,False)
            host.tofile(stream)
            if not i%128:print('CPU',i,len(primes),flush=True)
    meta['sha256']=sha(Path('full.bin').read_bytes())
    print('PASS CPU',meta['sha256'],flush=True)
    Path('full.json').write_text(json.dumps(meta,indent=1)+'\n')
if __name__=='__main__':main(sys.argv[1:])
