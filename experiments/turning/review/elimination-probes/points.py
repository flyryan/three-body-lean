"""Inspect both real layers at an apparent sign crossing."""
import ctypes as c,sys,json
from pathlib import Path
d=c.c_double
u=c.c_uint
def sample(r,t):
    y=t/(r*(1-abs(t)))
    a=(d*24)()
    status=(u*2)()
    cpu.get(d(r),d(y),status,a)
    return [list(a[j:j+12]) for j in [0,12]]
cpu=c.CDLL('./batch.so')
cfg=json.load(open('bench.json'))
x0,x1,t0,t1=cfg['bounds']
n=cfg['n']
def coords(i,j):
    return x0+(x1-x0)*(i+0.5)/n,t0+(t1-t0)*(j+0.5)/n
if __name__=='__main__':
 for line in open('pilot.log'):
    if not line.startswith('box'):continue
    i,j,k,status=map(int,line.split()[1:])
    r,t=coords(i,j)
    print('corner',i,j,k,'r',r,'t',t,'e',t/(r*(1-abs(t))))
    for a in [0,1]:
        for b in [0,1]:
            r,t=coords(i+a,j+b)
            h,v,R,W,G,S,L,US,UL,P,H,Y=sample(r,t)[k]
            print(*(f'{z:.6g}' for z in [h,v,R,W,G,S,L,P,H,Y,-L/S]))
