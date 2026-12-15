"""Numerical stress test of the order-seven launch predictions, outside Lean.

The trajectory code does not use the seventh-order polynomial or the torque
model used to derive the bounds. This script compares its output to them.
It checks the sign of the integrated torque and a second determination from
the regularized state. No floating point computation here is proof evidence.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from math import sqrt, isfinite
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import shlex
import subprocess
from locator import LOW, MID, HIGH, FAST, TRIALS, MARGIN, SPIN
from locator import forecast, window, location, center, split

HERE = Path(__file__).resolve().parent
FIRST, LAST = 19628, 19651
SUMMARY = {}


def require(ok,reason):
    if not ok:
        raise ValueError(reason)


def check(key,value,limit,site):
    if not isfinite(value) or abs(value)>limit:
        raise ValueError((site,key,value,limit))
    SUMMARY[key]=max(abs(value),SUMMARY.get(key,0))


def inspect(rows,stats,p,k):
    require(len(rows)==LAST+1-FIRST,"row count")
    require(int(stats["passes"])==LAST+1,"wrong last pass")
    require(int(stats["changes"])==1,"expected one spin sign change")
    for col,tol in [("dE",2e-9),("dj",2e-17),("dr",2e-9)]:
        check(col,float(stats[col]),tol,(p,k))
    for n in range(FIRST,LAST+1):
        t,rho,j,integrated,gap,h,direct=rows[n]
        require(all(isfinite(q) for q in rows[n]),(n,"nonfinite row"))
        site=(p,k,n)
        low,high=map(float,window(n))
        require(low<t<high,(site,t,low,high))
        check("range",rho-float(center(n)),0.006,site)
        check("spin",j-float(k-location(n)),float(SPIN),site)
        check("impulse",j-integrated,2e-17,site)
        check("h",h+2,1.5e-9,site)
        check("root",sqrt(direct)-sqrt(gap),2e-16,site)
        check("score",2*sqrt(gap)-float(abs(k-location(n))),float(MARGIN),site)
    n=min(rows,key=lambda i:rows[i][4])
    require(n==int(stats["closest"]),"earlier minimum")
    options,(lo,hi)=forecast(k)
    require(n in options,(p,k,n,options))
    require(float(lo)<=rows[n][4]<=float(hi),(p,k,n,rows[n][4],float(lo),float(hi)))
    if abs(k-MID)<=F(1,10**16):
        require(n==19639 and 5.7e-29<rows[n][4]<7.4e-29,(p,k,"midpoint"))
    return n


def orbit(exe,p,k,N=24,step=".5"):
    args=[str(exe),format(float(p),".17g"),format(float(k),".17g"),
          str(N),step,str(LAST),"rows:"+str(FIRST)]
    result=subprocess.run(args,text=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE,
                          check=True,timeout=120)
    rows={}
    for line in result.stdout.splitlines():
        pos,*values=line.split()
        require(len(values)==7 and int(pos) not in rows,line)
        rows[int(pos)]=tuple(map(float,values))
    stats=dict(item.split("=",1) for item in result.stderr.split())
    return inspect(rows,stats,p,k),rows,stats


def controls(rows,stats):
    bad=0
    for col,change in [(0,0.1),(1,1.0),(2,1e-14),(3,1e-16),(4,1e-25),(5,1e-8),(6,1e-26)]:
        changed=rows.copy()
        v=list(changed[19639])
        v[col]+=change
        changed[19639]=tuple(v)
        try:
            inspect(changed,stats,F(1),MID)
        except ValueError:
            bad+=1
        else:
            raise ValueError(("not rejected",col))
    print("rejected damaged diagnostic rows",bad,flush=True)


def compare(exe,full):
    count=0
    for p in [F(1),FAST]:
        for k in [LOW,MID,HIGH]:
            n,baseline,stats=orbit(exe,p,k)
            i,refined,_=orbit(exe,p,k,30,".375")
            count+=2
            require(n==i,"order change")
            for j in baseline:
                check("time change",refined[j][0]-baseline[j][0],1e-6,(p,k,j))
                check("spin change",refined[j][2]-baseline[j][2],3e-17,(p,k,j))
            t,_,spin,_,gap,_,_=refined[n]
            print("reference",float(p),float(k),n,f"{t:.10f}",f"{spin:.11g}",f"{gap:.11g}",flush=True)
            if p==1 and k==MID:
                controls(refined,stats)
        for side in [-1,1]:
            orbit(exe,p,MID+side*F(1,10**16))
            count+=1
        if not full:
            continue
        # Check both signs around each collision and each exchange.
        for n in TRIALS:
            for side in [-1,1]:
                k=location(n)+side*SPIN
                i,row,_=orbit(exe,p,k)
                require(i==n and min(side*row[n][2],side*row[n][3])>0,
                        ("contact",p,n,side))
                count+=1
                if n<TRIALS[-1]:
                    k=split(n)+side*MARGIN
                    i,row,_=orbit(exe,p,k)
                    require(i==n+int(side<0) and side*(row[n+1][4]-row[n][4])>0,
                            ("tie",p,n,side))
                    count+=1
            print("bracket",float(p),n,count,flush=True)
    print("worst errors",SUMMARY)
    print("checked",count,"trajectories",count*(LAST+1-FIRST),"late rows")


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--full",action="store_true",help="probe all 22+21 brackets at both speeds")
    args=parser.parse_args()
    with TemporaryDirectory(prefix="probe7-") as path:
        exe=Path(path)/"orbit"
        subprocess.run([*shlex.split(os.environ.get("CXX","c++")),"-O3","-std=c++17",
                        "-ffp-contract=off","-Wall","-Wextra","-Werror",
                        str(HERE/"trajectory.cpp"),"-o",str(exe)],check=True)
        compare(exe,args.full)


if __name__=="__main__":
    main()
