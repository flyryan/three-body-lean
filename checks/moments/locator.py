"""Exact rational evaluation of the 22 candidate scores. See WaveSevenResults.

The range of p is a theorem hypothesis. The same interval prediction works for
every speed in that range. Numbering starts at zero. A lower bound of zero
does not certify a collision. For theorems and rounding see the Lean sources.
"""
from argparse import ArgumentParser
from decimal import Decimal, ROUND_FLOOR, ROUND_CEILING, localcontext
from fractions import Fraction as F

LOW = -F(18031526,10**13)
MID = -F(18031521,10**13)
HIGH = -F(18031516,10**13)
FAST = 1+F(3,10**10)
TRIALS = range(19629,19651)
SPIN = F(9,10**16)
MARGIN = F(91,10**17)


def center(n):
    return F(3117652,100)+F(15615,10000)*(n-19639)


def location(n):
    v = F(993981891,10**9)
    r = center(n)
    return F(9,20)/v*(1-2/v**2/r)/r**2-F(180361783139,10**17)


def window(n):
    x = (n+F(1,2))/10**9
    return 1570796296*x,1570796358*x


def split(n):
    return (location(n)+location(n+1))/2


def forecast(k,delta=F(0)):
    if not (0<=delta and LOW <= k-delta and k+delta <= HIGH):
        raise ValueError("velocity interval is outside the proven strip")
    scores = {n:abs(k-location(n)) for n in TRIALS}
    best = min(scores.values())
    pad = MARGIN+delta
    shortlist = [n for n,v in scores.items() if v<=best+2*pad]
    return shortlist,(max(F(0),best-pad)**2/4,(best+pad)**2/4)


def display(pair):
    values=[]
    for val,direction in zip(pair,(ROUND_FLOOR,ROUND_CEILING)):
        with localcontext() as ctx:
            ctx.prec,ctx.rounding=19,direction
            values.append(str(Decimal(val.numerator)/Decimal(val.denominator)))
    return "["+", ".join(values)+"]"


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--k",type=F,default=MID,
                        help="sideways velocity, e.g. --k=-0.0000018031521")
    parser.add_argument("--delta",type=F,default=F(0),help="absolute uncertainty in k")
    parser.add_argument("--table",action="store_true",help="location intervals as well")
    args=parser.parse_args()
    print("velocity k",args.k,"absolute error",args.delta,"speed p in [1, 1.0000000003]")
    candidates,depth=forecast(args.k,args.delta)
    print("candidate pass numbers, zero based",candidates)
    for n in candidates:
        print("time",n,display(window(n)))
    print("all-future minimum distance",display(depth))
    if args.table:
        for n in TRIALS:
            q=location(n)
            print("contact",n,display((q-SPIN,q+SPIN)))
            if n<TRIALS[-1]:
                v=split(n)
                print("tie",n,n+1,display((v-MARGIN,v+MARGIN)))


if __name__=="__main__":
    main()
