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
    N=p.n*batch
    a=now()
    d=Device()
    meta['context']=duration(a)
    checks=[]
    times=[]
    try:
        a=now()
        mod=d.compile(p.src)
        fill,fwd,res,back=[d.function(mod,k) for k in ('fillgrid','forward','resultants','inverse')]
        meta['compile']=duration(a)
        a=now()
        b,x,f,r=(d.alloc(4*L) for L in [batch*p.w*p.m,batch*(p.n+4),N*p.m,N])
        meta['allocate']=duration(a)
        with open('full.bin','xb') as out:
            for i in range(0,len(primes),batch):
                a=now()
                ps=primes[i:i+batch]
                k=p.n*len(ps)
                coeff,params=p.prepare(ps)
                result=array('I',[0])*k
                t0=duration(a);a=now()
                d.upload(b,coeff);d.upload(x,params);d.sync()
                t1=duration(a);a=now()
                d.launch(fill,k*p.m,256,b,f,k*p.m)
                for s in reversed(range(p.steps)):d.launch(fwd,k*p.m//2,256,x,f,k*p.m//2,s)
                d.launch(res,k,128,x,f,r,k)
                for s in range(p.steps):d.launch(back,k//2,256,x,r,k//2,s)
                t2=duration(a);a=now()
                d.download(result,r)
                d.sync()
                t3=duration(a);a=now()
                checks+=p.test(ps,result,False)
                result.tofile(out)
                times.append((t0,t1,t2,t3,duration(a)))
                if i%(batch*8)==0:print(i,checks[-1],flush=True)
        a=now()
    finally:d.close()
    meta['teardown']=duration(a)
    meta['checks']=checks
    meta['timing']=times
    meta.update(dict(zip(('prepare','upload','compute','download','test_write'),[round(sum(arr),6) for arr in zip(*times)])))
    meta['sha256']=sha(Path('full.bin').read_bytes())
    print({k:v for k,v in meta.items() if k not in ('checks','timing','primes')},flush=True)
    Path('full.json').write_text(json.dumps(meta,indent=1)+'\n')
if __name__=='__main__':main(sys.argv[1:])
