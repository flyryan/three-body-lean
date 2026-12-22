import derive as q
from derive import val
from norms2 import dump,Zpoly
import time
q.src=q.json.load(open('rows11.json'))
H,B,D=val(7,1,0),val(7,0,0),val(8,0,1)
V=val(8,0,0)*H-val(8,1,0)*B
F=q.Z
for i,j in [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(3,0)]:
    F+=val(11,i,j)*H**(3-i-j)*(-B)**i*(-V)**j*D**(2-j)
    print(i,j,F.brief(),flush=True)
q.emit('J11',F)
dump('J11',Zpoly('G').resultant(Zpoly('J11'),2))
