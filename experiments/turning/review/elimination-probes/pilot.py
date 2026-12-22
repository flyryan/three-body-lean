"""Compare rounded CPU and GPU results on physical scale candidates."""
import ctypes as c, subprocess, sys, json, os
from time import perf_counter as tick
from pathlib import Path
from array import array
import hashlib
from gpuwork import Device
def run(n,bounds):
    assert 0<n<=16384 and len(bounds)==4 and os.environ["OMP_NUM_THREADS"]=="2"
    D=c.c_double
    y=array("I",[0])*(2*n*n)
    r=array("I",[0])*len(y)
    src=Path('batch.cu').read_bytes()
    stats=dict(n=n,bounds=bounds,input=hashlib.sha256(src).hexdigest(),workers=2)
    def t(key):
        nonlocal mark
        stamp=tick()
        stats[key]=round(stamp-mark,7)
        mark=stamp
    mark=tick()
    subprocess.run(['g++','-x','c++','-O3','-fopenmp','-ffp-contract=off','-fPIC','-shared','-std=c++17','batch.cu','-o','batch.so'],check=True)
    cpu=c.CDLL('./batch.so')
    cpu.look.argtypes=[c.c_void_p,c.c_uint]+[D]*4
    cpu.scan.argtypes=[c.c_void_p,c.c_uint]
    cpu.scan.restype=cpu.look.restype=None
    t('cpu_compile')
    cpu.look(r.buffer_info()[0],n,*bounds)
    t('cpu_seconds')
    d=Device()
    t('context')
    try:
        kernel=d.function(d.compile(src,'--fmad=false','--prec-div=true','--prec-sqrt=true'),'look')
        t('gpu_compile')
        dest=d.alloc(len(y)*4)
        d.sync()
        t('allocate')
        # The input is n and four real endpoints in the launch arguments.
        for i in range(3):
            d.launch(kernel,n*n,128,dest,n,*[D(x) for x in bounds])
            t('kernel_'+str(i))
        d.download(y,dest)
        d.sync()
        t('download')
        d.free(dest)
    finally:
        d.close()
    t('teardown')
    stats['digest']=hashlib.sha256(y).hexdigest()
    stats['cpu_digest']=hashlib.sha256(r).hexdigest()
    stats['words']=len(r)
    print(json.dumps(stats,sort_keys=True),flush=True)
    Path('bench.json').write_text(json.dumps(stats,indent=1)+'\n')
    if stats['digest']!=stats['cpu_digest']:
        cases=[i for i,(a,b) in enumerate(zip(y,r)) if a!=b]
        print('errors',len(cases),[(i,y[i],r[i]) for i in cases[:16]])
        raise ValueError('unequal')
    cpu.scan(y.buffer_info()[0],n)
    with open('output.bin','xb') as f:y.tofile(f)
if __name__=='__main__':run(int(sys.argv[1]),[float(a) for a in sys.argv[2:]] or [0.,1.431831618,-1.,1.])
