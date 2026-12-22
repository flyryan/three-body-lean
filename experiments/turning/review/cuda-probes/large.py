"""Test all ordered charts over a prime field, collisions deliberately included as controls."""
from array import array
from pathlib import Path
from time import perf_counter as tick
import hashlib,subprocess,ctypes as c,sys,json
from collections import Counter
from gpuwork import Device

def measure(start):
    return round(tick()-start,7)

def main(root,prime):
    p=prime
    import os
    assert os.environ.get("OMP_NUM_THREADS")=="2"
    name=str(p)
    assert p<=269 and p>11 and all(p%k for k in range(2,int(p**.5)+1))
    n=(p-1)**2*(p+1)
    stride=23
    from wide import wide
    src=wide(p)
    root='High'+str(p)+'.cu'
    Path(root).write_text(src)
    stats=dict(prime=p,grid=n,input=hashlib.sha256(src.encode()).hexdigest())
    tm=tick()
    it=array("I",[0]+[pow(i,-1,p) for i in range(1,p)])
    sq=array("I",[p])*p
    for i in range((p+1)//2):sq[i*i%p]=i
    rows=array('I',[0])*(n*stride)
    ref=array('I',[0])*(n*stride)
    stats['buffers']=measure(tm)
    tm=tick()
    subprocess.run(["g++","-x","c++","-O3","-march=native","-fopenmp","-fPIC","-shared","-std=c++17","-DPRIME="+name,root,"-o","survey"+name+".so"],check=True)
    cpu=c.CDLL("./survey"+name+".so").survey
    cpu.argtypes=[c.c_void_p,c.c_void_p,c.c_void_p,c.c_uint]
    cpu.restype=None
    stats['cpu_compile']=measure(tm)
    tm=tick()
    cpu(it.buffer_info()[0],sq.buffer_info()[0],ref.buffer_info()[0],n)
    stats['cpu_eval']=measure(tm)
    tm=tick()
    d=Device()
    stats['context']=measure(tm)
    try:
        tm=tick()
        mod=d.compile(src,'-DPRIME='+name)
        f=d.function(mod,"survey")
        stats['gpu_compile']=measure(tm)
        tm=tick()
        m,s,y=[d.alloc(4*len(a)) for a in (it,sq,rows)]
        d.sync()
        stats['allocate']=measure(tm)
        tm=tick()
        d.upload(m,it);d.upload(s,sq);d.sync()
        stats['upload']=measure(tm)
        timings=[]
        for _ in range(3):
            tm=tick()
            d.launch(f,n,128,m,s,y,n)
            timings.append(measure(tm))
        stats['kernel']=timings
        tm=tick()
        d.download(rows,y);d.sync()
        stats['download']=measure(tm)
        for a in (m,s,y):d.free(a)
    finally:
        d.close()
    tm=tick()
    assert rows==ref,"CPU and GPU differ"
    stats['compared']=len(ref)
    stats['digest']=hashlib.sha256(rows).hexdigest()
    stats['cases']=dict(Counter(rows[::stride]))
    stats['roots']=dict(Counter(rows[1::stride])+Counter(rows[12::stride]))
    assert set(stats['roots'])<={0,1,2,3,9,10,11,12,13,14,15,16,17,18}
    keys=stats['cases']
    assert 2*n-stats['roots'][0]==keys.get(4,0)+keys.get(6,0)+2*keys.get(7,0)
    def key(k):return ((k//(p+1))%(p-1)+1,k% (p+1),k//(p*p-1)+1)
    for code in [3,10,13,18]:
        if code==3:
            slots=[key(k) for k,y in enumerate(rows[::stride]) if y==3]
        else:
            slots=[(*key(k),rows[k*stride+j+1]) for j in (1,12) for k,y in enumerate(rows[j::stride]) if y==code]
        stats['slot'+str(code)]=slots
    stats['compare_histogram']=measure(tm)
    with open("result"+name+".bin","xb") as out:rows.tofile(out)
    stats['one_gpu_with_transfers']=round(stats['kernel'][0]+stats['upload']+stats['download'],7)
    stats['speed_over_omp2']=round(stats['cpu_eval']/stats['one_gpu_with_transfers'],2)
    print(json.dumps({k:v if not isinstance(v,list) or len(v)<8 else len(v) for k,v in stats.items()},sort_keys=True),flush=True)
    Path('result'+name+'.json').write_text(json.dumps(stats,sort_keys=True,indent=2)+'\n')
for arg in sys.argv[2:]:
    main(sys.argv[1],int(arg))
