"""Compiled modes on one and three CPU workers and on a single GPU, then a separate closed-form oracle."""
import time,ctypes as C,json,sys,subprocess,hashlib,datetime
from pathlib import Path as P
from array import array
from gpuwork import Device
def clock():return time.perf_counter()
def utc():return datetime.datetime.now(datetime.timezone.utc).isoformat()
report={'start':utc(),'threads':3}
def timed(k,fn,*args):
    t=clock()
    x=fn(*args)
    report[k]=clock()-t
    print(k,report[k],flush=True)
    return x
if not __debug__:raise SystemExit(2)
src=P('modes.cu').read_text()
n=8190**2
report['rows']=n
report['sources']={k:hashlib.sha256(P(k).read_bytes()).hexdigest() for k in ['modes.cu','oracle.cc','bench.py']}
print('START',report,flush=True)
timed('cpu_build',subprocess.run,['g++','-O3','-std=c++17','-fPIC','-march=native','-fopenmp','-shared','-x','c++','modes.cu','oracle.cc','-o','trial.so']).check_returncode()
m=C.CDLL('./trial.so')
for fn in [m.fill,m.cpu,m.reference]:fn.restype=None
trial=2**20
addr=lambda a:C.c_void_p(a.buffer_info()[0])
a=array('I',[0])*n
b=array('I',[0])*n
assert a.itemsize==4
timed('input_init',m.fill,addr(a),n,0)
m.fill(addr(b),n,0)
timed('cpu_one_prefix',m.cpu,addr(b),trial,1)
t=clock()
d=timed('gpu_context',Device)
mod=timed('gpu_nvrtc',d.compile,src)
f=d.function(mod,'run')
buf=timed('gpu_alloc',d.alloc,n*4)
timed('gpu_upload',d.upload,buf,a)
timed('gpu_kernel',d.launch,f,n,128,buf,n)
timed('gpu_download',d.download,a,buf)
d.free(buf)
d.close()
report['gpu_total']=clock()-t
assert a[:trial]==b[:trial]
m.fill(addr(b),trial,0)
timed('cpu_three_full',m.cpu,addr(b),n,3)
assert memoryview(a).cast('B')==memoryview(b).cast('B')
assert hashlib.sha256(a).digest()==hashlib.sha256(b).digest()
report['outputs_sha256']=hashlib.sha256(a).hexdigest()
v=(C.c_ulonglong*12)()
timed('closed_form',m.reference,addr(a),n,0,v)
report['counts']=dict(zip('formula_mismatch excluded plus_cancel minus_cancel determinant_zero equal_height_error weighted_error both_zero feedback_survived invalid_marker swapped_changed sum_zero'.split(),list(v)))
print(report['counts'],flush=True)
assert all(v[k]==0 for k in (0,5,6,7,8,9))
assert v[2] and v[3] and v[4] and v[4]==v[11]
assert v[10]>n//2
# Explicit changed entries must be detected by the independent oracle.
bad=(C.c_ulonglong*12)()
for j in [11,26,68,105]:b[(j-1)*8190+7]^=1
m.reference(addr(b),8190*110,0,bad)
assert bad[0]==4
report['changed_detected']=bad[0]
report['end']=utc()
print("PASS",json.dumps(report,sort_keys=True),flush=True)
P('report.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
