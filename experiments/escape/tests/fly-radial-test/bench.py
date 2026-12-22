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
src=P('poles.cu').read_text()
n=498**2 * 497
report['rows']=n
report['sources']={k:hashlib.sha256(P(k).read_bytes()).hexdigest() for k in ['poles.cu','oracle.cc','bench.py']}
print('START',report,flush=True)
timed('cpu_build',subprocess.run,['g++','-O3','-std=c++17','-fPIC','-march=native','-fopenmp','-shared','-x','c++','poles.cu','oracle.cc','-o','trial.so']).check_returncode()
m=C.CDLL('./trial.so')
for fn in [m.fill,m.cpu,m.reference]:fn.restype=None
trial=2**20
addr=lambda a:C.c_void_p(a.buffer_info()[0])
a=array('Q',[0])*n
b=array('Q',[0])*n
assert a.itemsize==8
timed('input_init',m.fill,addr(a),n,0)
m.fill(addr(b),n,0)
timed('cpu_one_prefix',m.cpu,addr(b),trial,1)
t=clock()
d=timed('gpu_context',Device)
mod=timed('gpu_nvrtc',d.compile,src)
f=d.function(mod,'run')
buf=timed('gpu_alloc',d.alloc,n*8)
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
report['counts']=dict(zip('mismatch zero_mass_sum central loss longitudinal_zero zero_matrix spin_zero joint_loss extra_inverse_survived invalid_marker loss_equal_coeff spin_without_isotropic'.split(),list(v)))
print(report['counts'],flush=True)
assert all(v[k]==0 for k in (0,5,7,9,10,11))
assert v[2] and v[3] and v[4] and v[6]
assert v[8]<n//100
# Explicit changed entries must be detected by the independent oracle.
bad=(C.c_ulonglong*12)()
for j in [11,26,68,105]:b[(j-1)*498+7]^=1
m.reference(addr(b),498*110,0,bad)
assert bad[0]==4
report['changed_detected']=bad[0]
report['end']=utc()
print("PASS",json.dumps(report,sort_keys=True),flush=True)
P('report.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
