"""Small CPU-timed NVRTC/driver interface. Launch under the team lock."""
import ctypes as c
import os
import time
from contextlib import contextmanager

ptr=c.c_void_p
u32=c.c_uint
size=c.c_size_t
tick=time.perf_counter

def check(ret):
    if ret:
        raise RuntimeError(f"GPU returned {ret}")

class Device:
    def __init__(self):
        self.cu=c.CDLL("libcuda.so.1")
        self.nv=c.CDLL(os.environ["NVRTC_SO"])
        self.ctx=ptr()
        self.modules=[]
        check(self.cu.cuInit(0))
        check(self.cu.cuCtxCreate_v2(c.byref(self.ctx),0,0))

    def close(self):
        if self.ctx.value:
            check(self.cu.cuCtxDestroy_v2(self.ctx))
            self.ctx=ptr()

    def compile(self, src, *options):
        nv=self.nv
        nvprog=ptr()
        if isinstance(src,str):
            src=src.encode("utf-8")
        check(nv.nvrtcCreateProgram(c.byref(nvprog),src,b"test.cu",0,None,None))
        try:
            flags=["--std=c++17","--gpu-architecture=sm_89"]+list(options)
            opts=(c.c_char_p*len(flags))(*[opt.encode() for opt in flags])
            status=nv.nvrtcCompileProgram(nvprog,len(flags),opts)
            length=size()
            check(nv.nvrtcGetProgramLogSize(nvprog,c.byref(length)))
            buf=c.create_string_buffer(length.value)
            check(nv.nvrtcGetProgramLog(nvprog,buf))
            self.log=buf.value.decode()
            if status:
                raise RuntimeError(self.log)
            check(nv.nvrtcGetCUBINSize(nvprog,c.byref(length)))
            binary=c.create_string_buffer(length.value)
            check(nv.nvrtcGetCUBIN(nvprog,binary))
        finally:
            check(nv.nvrtcDestroyProgram(c.byref(nvprog)))
        mod=ptr()
        check(self.cu.cuModuleLoadData(c.byref(mod),binary))
        self.modules.append(mod)
        return mod

    def function(self,module,name):
        f=ptr()
        check(self.cu.cuModuleGetFunction(c.byref(f),module,name.encode("ascii")))
        return f

    def alloc(self,nbytes):
        if not 0<nbytes<=2**31:
            raise ValueError(nbytes)
        p=ptr()
        check(self.cu.cuMemAlloc_v2(c.byref(p),size(nbytes)))
        return p

    def free(self,p):
        check(self.cu.cuMemFree_v2(p))

    def zero(self,p,nbytes):
        check(self.cu.cuMemsetD8_v2(p,0,size(nbytes)))

    def upload(self,p,host):
        view=memoryview(host)
        x=(c.c_char*view.nbytes).from_buffer(view)
        check(self.cu.cuMemcpyHtoD_v2(p,x,size(view.nbytes)))

    def download(self,host,p):
        view=memoryview(host)
        x=(c.c_char*view.nbytes).from_buffer(view)
        check(self.cu.cuMemcpyDtoH_v2(x,p,size(view.nbytes)))

    def sync(self):
        check(self.cu.cuCtxSynchronize())

    def launch(self,f,n,block,*args):
        """n is the total lane count. Pass ctypes objects or Python uint32s."""
        a=[u32(x) if isinstance(x,int) else x for x in args]
        params=(ptr*len(a))(*(c.addressof(x) for x in a))
        check(self.cu.cuLaunchKernel(f,(n+block-1)//block,1,1,block,1,1,0,None,params,None))
        self.sync()
