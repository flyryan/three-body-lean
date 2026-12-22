"""Independent dense Sylvester checks of each interpolated eliminant.
Production trial is on the two irreducible factors. For this calculation
the only input constants are integers, even if the originating row had a denominator.
"""
from array import array
import ctypes as c, os, json, hashlib, sys, subprocess
from flint import nmod_mat, nmod_poly, fmpz
from time import perf_counter as now
from pathlib import Path
from math import factorial,prod
from gpuwork import Device
def sha(s):return hashlib.sha256(s).hexdigest()
U=c.c_uint
class Plan:
 def __init__(self,pair):
    self.entries=[]
    for a in pair:
        data=json.loads(Path(a).read_text())
        d=max(x[1] for x in data)
        t=max(x[0] for x in data)
        assert all(x[2]==0 for x in data)
        g=[[0]*(t+1) for _ in range(d+1)]
        for i,j,k,b in data:g[j][i]=b
        self.entries.append((d,t,g,sum(abs(x[3]) for x in data)))
    (self.da,u,self.A,n1),(self.db,v,self.B,n2)=self.entries
    self.m=self.da+self.db+2
    self.w=1<<max(u,v).bit_length()
    self.deg=self.da*v+self.db*u
    self.steps=self.deg.bit_length()
    self.n=1<<self.steps
    self.cap=factorial(self.da+self.db)*(n1**self.db)*(n2**self.da)*2
    self.info=dict(pair=pair,da=self.da,db=self.db,dr1=u,dr2=v,bound=self.deg,bitcap=self.cap.bit_length(),n=self.n,width=self.w)
    self.src=(f'#define DA {self.da}\n#define DB {self.db}\n#define NS {self.steps}\n#define WIDTH {self.w}\n'+Path('Project.cu').read_text()).encode()
    self.info['source']=sha(self.src)
    self.root={}
 def primes(self,count,start=(1<<30)):
    N=self.n
    for j in range((start-2)//N,1,-1):
        p=j*N+1
        if fmpz(p).is_prime():
            w=next(pow(x,j,p) for x in range(2,100) if pow(x,j*(N//2),p)==p-1)
            assert pow(w,N//2,p)==p-1
            self.root[p]=w
            if len(self.root)>=count:break
    assert len(self.root)==count
    return list(self.root)
 def prepare(self,primes):
    coeff=array('I')
    params=array('I')
    for p in primes:
        k=(1<<64)//p
        params.extend([p,k&0xffffffff,k>>32,pow(self.n,-1,p)])
        w=self.root[p]
        x=1
        for i in range(self.n):
            params.append(x)
            x=x*w%p
        assert x==1
        for row in self.A+self.B:
            coeff.extend(x%p for x in row)
            coeff.extend([0]*(self.w-len(row)))
    assert len(coeff)==len(primes)*self.m*self.w
    return coeff,params
 def direct(self,p,r,mut=0):
    a,b=self.da,self.db
    def row(g):
        v=[int(nmod_poly([k%p for k in f],p)(r)) for f in g]
        return v[::-1]
    x,y=row(self.A),row(self.B)
    if mut==1:x[0]=(x[0]+1)%p
    if mut==2:y[-1]=(y[-1]+1)%p
    S=[[0]*j+x+[0]*(b-1-j) for j in range(b)]
    S+=[[0]*j+y+[0]*(a-1-j) for j in range(a)]
    return int(nmod_mat(S,p).det())
 def test(self,primes,out,mode):
    details=[]
    for j,p in enumerate(primes):
        a=out[j*self.n:(j+1)*self.n]
        assert len(a)==self.n and max(a)<p
        y=nmod_poly(list(a),p)
        assert 0<y.degree()<=self.deg
        bad=0
        rs=[0,1,p-1,2,p-2,37648,10912345,p//5,self.root[p],pow(self.root[p],19,p)] if mode else [10912345]
        for r in rs:
            val=int(y(r))
            oracle=self.direct(p,r)
            assert val==oracle,(p,r,val,oracle)
            if mode and r in (1,37648,10912345):
                for d in (1,2):bad+=self.direct(p,r,d)!=val
        if mode:assert bad>=4
        details.append((p,y.degree(),len(rs),bad))
    return details
def duration(t):return round(now()-t,6)
def main(count,pair):
    assert os.environ["OMP_NUM_THREADS"]=="2"
    stats={}
    a=now()
    p=Plan(pair)
    primes=p.primes(count)
    stats.update(p.info)
    coeff,params=p.prepare(primes)
    n=p.n*len(primes)
    host=array('I',[0])*n
    result=array('I',[0])*n
    data=array('I',[0])*(n*p.m)
    stats['prepare']=duration(a)
    a=now()
    Path('Run.cu').write_bytes(p.src)
    subprocess.run(['g++','-x','c++','-O3','-fPIC','-march=native','-fopenmp','-shared','-std=c++17','Run.cu','-o','Run.so'],check=True)
    cpu=c.CDLL('./Run.so')
    stats['cpu_compile']=duration(a)
    def ptr(s):return c.c_void_p(s.buffer_info()[0])
    b,x,f,r=map(ptr,(coeff,params,data,host))
    a=now()
    cpu.fillgrid(b,f,n*p.m)
    for d in reversed(range(p.steps)):cpu.forward(x,f,n*p.m//2,d)
    t=now()
    cpu.resultants(x,f,r,n)
    stats['cpu_elimination']=duration(t)
    for d in range(p.steps):cpu.inverse(x,r,n//2,d)
    stats['cpu_compute']=duration(a)
    a=now()
    dev=Device()
    stats['context']=duration(a)
    try:
        a=now()
        mod=dev.compile(p.src)
        fill,fwd,res,back=[dev.function(mod,k) for k in ('fillgrid','forward','resultants','inverse')]
        stats['gpu_compile']=duration(a)
        a=now()
        b,x,f,r=(dev.alloc(4*len(s)) for s in (coeff,params,data,result))
        stats['alloc']=duration(a)
        a=now()
        dev.upload(b,coeff);dev.upload(x,params);dev.sync()
        stats['upload']=duration(a)
        stats['compute']=[]
        for step in range(3):
            a=now()
            dev.launch(fill,n*p.m,256,b,f,n*p.m)
            for d in reversed(range(p.steps)):dev.launch(fwd,n*p.m//2,256,x,f,n*p.m//2,d)
            t=now()
            dev.launch(res,n,128,x,f,r,n)
            mid=duration(t)
            for d in range(p.steps):dev.launch(back,n//2,256,x,r,n//2,d)
            stats['compute'].append([duration(a),mid])
        a=now()
        dev.download(result,r)
        stats['download']=duration(a)
        a=now()
    finally:dev.close()
    stats['teardown']=duration(a)
    stats['gpu']=sha(result)
    stats['cpu']=sha(host)
    print(json.dumps(stats),flush=True)
    if host!=result:
        print([(i,j,k) for i,(j,k) in enumerate(zip(host,result)) if j!=k][:6])
        raise ArithmeticError('mismatch')
    a=now()
    stats['checks']=p.test(primes,host,True)
    stats['validation']=duration(a)
    print('Direct',stats['checks'][:3],stats['validation'],flush=True)
    Path('stats.json').write_text(json.dumps(stats,indent=1)+'\n')
    with open('results.bin','xb') as f:host.tofile(f)
if __name__=='__main__':main(int(sys.argv[1]),sys.argv[2:])
