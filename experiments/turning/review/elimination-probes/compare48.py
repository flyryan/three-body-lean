"""Compare exact cleared moment recurrence with an independent particle calculation."""
from pathlib import Path
from hashlib import sha256
from flint import fmpq as F
import derive as D, json
D.src=json.load(open('rows11.json'))
expect=Path('mirror-eleven.txt')
assert sha256(expect.read_bytes()).hexdigest()=='0c084303185b278a35811581801273916bc001faa4f78b4c721e9ed3d5c3615b'
coeff={n:[(i,j,D.val(n,i,j)) for i,j in sorted(set((keys.count('r'),keys.count('w')) for a,b,keys in s))] for n0,s in D.src.items() for n in [int(n0)]}
neg=0
for index,line in enumerate(expect.read_text().splitlines(),1):
    def rat(s):
        a,_,b=s.partition('/')
        return F(int(a),int(b or 1))
    r,h,e,R,W,*target=map(rat,line.split())
    assert len(target)==7 and target[0]==0
    def at(c):
        return c.n(r,r*e,h)/c.d(r,r*e,h)
    for n in range(6,12):
        out=sum(R**i*W**j*at(c) for i,j,c in coeff[n])
        assert out==target[n-5],(index,n,out,target[n-5])
        neg+=int(out!=-target[n-5])
assert index==48
print('PASS',index,'rows,',6*index,'V6-V11 values,',neg,'negated controls,', index,'V5 zeros read back from the independent file')
