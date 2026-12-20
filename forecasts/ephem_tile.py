"""Propose a tight last endpoint for the published 3-4-5 kernel checks.

Reads the generated BurrauProof package of flyryan/three-body-lean. The
kernel verifies the last eight steps and the join with the other blocks.
"""
import argparse
from pathlib import Path
from fractions import Fraction as Q
from shutil import copyfile

def get_ints(f):
    data = f.read_bytes()
    i = 0
    vals = []
    while i < len(data):
        n = int.from_bytes(data[i:i+4], 'big')
        vals.append(int.from_bytes(data[i+4:i+4+n], 'big'))
        i += n+4
    if i != len(data) or len(vals) != 45:
        raise ValueError("not a tile")
    return vals

def narrow(f):
    bits,n,_,_,_,s,h,*pack=get_ints(f)
    def at_one(pos, neg):
        mask=(1<<bits)-1
        p=v=0
        for i in range(n):
            a=(pos&mask)-(neg&mask)
            p+=a
            v+=i*a
            pos >>= bits
            neg >>= bits
        if pos+neg: raise ValueError("overflow")
        return Q(p,s),Q(v,h)
    p,v=zip(*(at_one(*pack[2*i:2*i+2]) for i in range(9)))
    print("end-position and velocity proposals")
    for vec in [p,v]:
        print(*[float(q) for q in vec])
    print("terminal tracking costs", *[float(Q(a,s)) for a in pack[-2:]])
    den=10**20
    def tri(lst):
        return "("+",".join("!["+",".join(f"{round(q*den)}/{den}" for q in lst[j:j+3])+"]"
                           for j in [0,3,6])+")"
    e=f"1/{den//10**6}"
    return f"⟨72,\n  {tri(p)},\n  {tri(v)},\n  {e},{e}⟩"

def propose(root):
    src=root/"BurrauProof"
    folder=Path(".ephem/BurrauProof")
    folder.mkdir(exist_ok=True,parents=True)
    for i in range(3888,3896):
        name=f"tile{i:04d}.bin"
        copyfile(src/name, folder/name)
    goal=narrow(src/name)
    constants="""module
public import ThreeBody.SpaceNewtonRadixLedger
@[expose] public section
namespace Ephem

def fine : ThreeBody.Space.Newton.Box := """+goal+"\n\nend Ephem\n"
    # Untrusted generator proposes statements only, never run a polyglot input.
    last=(src/"Block3888.lean").read_text()
    if last.count("Burrau.terminal")!=2 or last.count("by decide +kernel")!=8:
        raise ValueError("terminal block is not the public 8-step proof")
    last=last.replace("module\n","module\npublic import Ephem.Fine\n",1)
    last=last.replace('"BurrauProof/tile','".ephem/BurrauProof/tile')
    last=last.replace("Burrau.terminal","Ephem.fine").replace("part3888","endpoint3888")
    main=(root/"BurrauKernel.lean").read_text()
    imports="\n".join(k for k in main.splitlines() if k.startswith("import BurrauProof.Block") and not k.endswith("3888"))
    proof=main.split("theorem checked :",1)[1].split("\n\n",1)[0]
    if imports.count("import BurrauProof.Block")!=81 or proof.count("part3888")!=1: raise ValueError("join")
    proof=proof.replace("Burrau.terminal","Ephem.fine").replace("part3888","endpoint3888")
    join="module\npublic import Ephem.Fine\nimport EphemTightBlock\n"+imports+"\n\nnamespace ThreeBody.Space.Newton.Radix\n\npublic theorem checkedFine :"+proof+"\n\nend ThreeBody.Space.Newton.Radix\n"
    for filename,txt in [("Ephem/Fine.lean",constants),("EphemTightBlock.lean",last),("EphemTightJoin.lean",join)]:
        dst=Path(filename)
        if dst.exists() and dst.read_text()!=txt: raise RuntimeError(f"inconsistent {dst}")
        if not dst.exists(): dst.write_text(txt)
        print("verified generator output",filename)

if __name__=="__main__":
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument("root",type=Path)
    propose(args.parse_args().root)
