from pathlib import Path
import runpy
globals().update({n:s for n,s in runpy.run_path(str(Path(__file__).with_name('rate_fibre.py'))).items() if n[0]!='_'})

def pulls(m,Q,g):
    return [add(*(scale(g*m[j]/lens(sub(Q[j],Q[i]))**3,sub(Q[j],Q[i]))
                  for j in I if j!=i)) for i in I]
def potential(m,Q,g):
    return sum(g*m[i]*m[j]/lens(sub(Q[i],Q[j])) for i,j in combinations(I,2))
if __name__=='__main__':
    counts=[0,0,0]
    for p,m in diagrams():
        a,b=cycle(p)[:2]
        for Q in [center(m,p),center(m,[O,a,scale(-3,a)])]:
            for V in [Q,center(m,[a,b,cross(a,b)])]:
                K=kinetic(m,V)
                for i,k in enumerate([F(1,3),F(1),F(5)]):
                    g=k*K/potential(m,Q,1)
                    A=pulls(m,Q,g)
                    U=potential(m,Q,g)
                    h=K-U
                    assert center(m,A)==A and spin(m,Q,A)==O
                    y=work(m,V,V)+work(m,Q,A)
                    assert y==2*h+U and y!=2*h-U
                    assert U==k*K and (y>0)==(i<2)
                    counts[i]+=1
    print('PASS',counts,'positive, zero and negative energies by direct pair pulls,',sum(counts),'wrong signs rejected')
