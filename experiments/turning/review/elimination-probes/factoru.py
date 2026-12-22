from gg import *
from isolate import variations
for m in [4,1,8]:
    u=read(f'mult{m}.hex')
    print('squarefree',info(u),flush=True)
    for i,(g,n) in enumerate(u.factor()[1]):
        assert n==1
        print('factor',i,'degree',g.degree(),'variations',variations(g),'at 1',int(g(1)>0),flush=True)
        write(f'part{m}x{i}.hex',g)
