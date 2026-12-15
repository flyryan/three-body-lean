"""Compare complete exact-rational launches to the Lean reader, including uncertainty."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from subprocess import run,PIPE
import sys

from locator import LOW,MID,HIGH,TRIALS,MARGIN,SPIN,forecast,window,location,split


def two(q):
    return f"{q.numerator} {q.denominator}"


def queries():
    for i in range(257):
        x=LOW+i*(HIGH-LOW)/256
        yield x,F(0)
        yield x,min(x-LOW,HIGH-x,F(1,10**15))
    for n in TRIALS:
        for v in [location(n)]+([split(n)] if n!=TRIALS[-1] else []):
            for offset in [-2*MARGIN,-MARGIN,-SPIN,F(0),SPIN,MARGIN,2*MARGIN]:
                yield v+offset,F(0)
                yield v+offset,MARGIN
    for delta in [F(1,10**16),F(7,10**15),HIGH-MID,HIGH-MID+F(1,10**60)]:
        yield MID,delta
    for k in (LOW,MID,HIGH):
        yield k,-F(1,10**32)
        yield k,F(1,10**32)
    yield LOW-F(1,10**100),F(0)
    yield HIGH+F(1,10**100),F(0)


def expected(k,d):
    try:
        options,(lo,hi)=forecast(k,d)
    except ValueError:
        return "outside"
    out=[f"ok {two(lo)} {two(hi)} {len(options)}"]
    for n in options:
        a,b=window(n)
        out.append(f"{n} {two(a)} {two(b)}")
    return " ".join(out)


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--source",type=Path,default=Path(__file__).with_name("RunForecast.lean"))
    args=parser.parse_args()
    cases=[(two(k)+" "+two(d),expected(k,d)) for k,d in queries()]
    for s in ["", "1 x 0 1","0 0 0 1","1 2 0 0","1 -2 0 1","0 1 0 1 0"]:
        cases.append((s,"invalid"))
    result=run(["lean","-j1","-DwarningAsError=true","--run",str(args.source)],
               input="".join(i+"\n" for i,_ in cases),stdout=PIPE,text=True)
    if result.returncode:
        print(result.stdout[:2000],file=sys.stderr)
        raise SystemExit("failed Lean run")
    lines=result.stdout.splitlines()
    if len(cases)!=len(lines):
        raise ValueError((len(cases),len(lines),lines[:1]))
    counts=Counter()
    for (s,answer),actual in zip(cases,lines):
        if answer!=actual:
            raise ValueError((s,answer,actual))
        counts["list:"+actual.split()[5] if actual.startswith("ok ") else actual]+=1
    print("PASS",len(cases),dict(sorted(counts.items())))


if __name__=="__main__":
    main()
