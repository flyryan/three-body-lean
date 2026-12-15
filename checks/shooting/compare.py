"""Read Lean midpoint lines on stdin and cross-check with independent orders."""
import argparse
import sys
from fractions import Fraction as F
from homology import generate, check
from bracket import launch_terms, majorant, rat, trap, show, SCALE


def rows(src):
    rows = {}
    for line in src:
        if not line.startswith(("p ","e ")):
            continue
        tag,value,mid,rad = line.split()
        key = tag,value
        check(key not in rows, "duplicate input")
        rows[key] = F(mid),F(rad)
    expected = [("p",v) for v in "1 5/4 2 5 10 20 31".split()]
    expected += [("e",v) for v in "-2/3 -1/2 0 1 2 10 319".split()]
    check(set(rows)==set(expected),"incomplete Lean test")
    return rows


def evaluate(orders,src):
    trials = rows(src)
    inside = {}
    for test,(mid,r) in trials.items():
        check(r == F(1,2**31),"error budget")
        inside[test] = mid-r,mid+r
    for order in orders:
        terms = generate(order)
        poly,weights = launch_terms(terms),majorant(terms)
        print("order",order,"monomials",sum(map(len,terms)),flush=True)
        del terms
        for test in trials:
            kind,val = test
            k,_ = trap(weights,poly,kind,rat(val))
            lo,hi=map(lambda x:F(x,SCALE),k)
            a,b = inside[test]
            check(a < lo <= hi < b, "strict inclusion failed "+repr(test))
            inside[test] = lo,hi
            print(kind,val,show(k,30),flush=True)
    print("All",len(trials),"inputs passed all",len(orders),"strict inclusions.")


if __name__=="__main__":
    opts=argparse.ArgumentParser()
    opts.add_argument("--orders",nargs="+",type=int,default=[6,8,10])
    evaluate(opts.parse_args().orders,sys.stdin)
