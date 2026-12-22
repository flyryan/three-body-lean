"""Adapt the independent absolute acceleration and interpolation checks to 0,2,4,6."""
from pathlib import Path
code=Path(__file__).with_name('zero_ribbon.py').read_text()
# Reuse calculation definitions, but solve the mass pencil at the new diagram.
base=code[:code.index('def certify():')].replace('p=67','p=67\nX=(0,2,4,6)').replace('55,4,42,33','55,11,56,12').replace('38,55,1,37','48,47,46,43').replace("SITES/'LineRecast'","D/'LineHinge'")
exec(compile(base,'zero_ribbon.py at equal spacings','exec'))
cases=[(0,-8,False),(1,3,False),(2,4,False),(35,14,False)]
def algebra():
    P=interpolate()
    Q=load_cert('Certificates','eliminator')
    f={(0,0):1}
    for i in range(8):
        for a in (0,1,2,35):
            f=mul(f,{(1,0):1,(0,0):-a})
    assert total(P,Q)==f
    changed=0
    for i,j in enumerate(Q):
        for addr,v in list(j.items())[::20]:
            j[addr]+=1
            assert total(P,Q)!=f
            j[addr]=v
            changed+=1
    print('PASS full polynomial identity',len(f),sum(map(len,Q)),changed,'wrong multipliers detected')
    for t,h,flip in cases+[(None,1,False)]:
        pole=t is None
        Q=load_cert('Certificates','toward' if pole else 'at'+str(t))
        sample=(lambda z:regular(z,1,0)) if pole else (lambda z:regular(t,z))
        coords=[(q,sample(q)[:2]) for q in range(48) if sample(q)]
        H,vals=zip(*coords)
        F=[{(a,0):s for a,s in enumerate(fit(H,f)) if s} for f in zip(*vals)]
        assert total(F,Q)=={(1,0):1,(0,0):(-h)%p}
    print('PASS 4 finite directions and one zero contraction rate')
    def slopes(fun):
        samples=[(j,val[:2]) for j in range(49) if (val:=fun(j)) is not None]
        nodes,vals=zip(*samples)
        assert 0 in nodes and len(nodes)>=40
        z=[fit(nodes,v) for v in zip(*vals)]
        assert not any(any(r[-10:]) for r in z)
        return tuple(w[1] for w in z)
    x,y=slopes(lambda j:regular(1+j,1,0)),slopes(lambda j:regular(1,1,j))
    assert x==(55,21) and y==(38,43) and (x[0]*y[1]-x[1]*y[0])%p, (x,y)
    print('PASS pole slopes',x,y,'determinant',(x[0]*y[1]-x[1]*y[0])%p)
special=code[code.index('def singular():'):code.index("if __name__=='__main__'")]
special=special.replace("[(21,16,63),(52,15,17),(64,24,26),(47,8,22),(26,53,65)]","[(31,10,57),(66,18,44),(26,30,47),(31,55,12)]")
special=special.replace('if t!=-7:', 'if t!=1:')
exec(compile(special,'independent directional interpolation','exec'))
if __name__=='__main__':
    compare()
    singular()
    algebra()
