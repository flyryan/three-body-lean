"""Derive the zero-shear volume terms from the formal force recurrence."""
import json
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'zero-site-probes'))
from forms import projected

data,vs,seen=projected()
out={}
for n,poly in data.items():
    if n<6: continue
    out[n]=[]
    for powers,c in poly.to_dict().items():
        term=[x for x,k in zip(vs,powers) for _ in range(k)]
        assert 'r' in term and not set(term)&{'z','y'}
        term.remove('r')
        out[n].append([int(c.p),int(c.q),[x for x in term if x not in ('l','a')]])
print(json.dumps(out,separators=(',',':')))
