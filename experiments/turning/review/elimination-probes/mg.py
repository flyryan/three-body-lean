from pathlib import Path
import json
from flint import nmod_poly
from array import array
def mods(folder):
    f=Path(folder)
    c=json.load(open(f/'stats.json'))
    d={}
    with open(f/'results.bin','rb') as inp:
        for p,degree,*_ in c['checks']:
            a=array('I')
            a.fromfile(inp,c['n'])
            d[p]=nmod_poly(list(a),p)
            assert d[p].degree()==degree
    return d
a,b=mods('../syl01'),mods('../syl03')
for p in sorted(set(a).intersection(b)):
    g=a[p].gcd(b[p])
    print('gcd',p,g.degree(),[(f.degree(),n) for f,n in g.factor_squarefree()[1]],flush=True)
