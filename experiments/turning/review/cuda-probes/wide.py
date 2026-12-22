"""All three ordered gaps and the entire projective direction, at small good primes.
Use the representative with first gap of T zero. 'inf' is the chart edge J=0.
"""
from higher import higher

def wide(prime):
    s=higher(prime)
    s=s[:s.index('    FUN F K()')]+r"""
    FUN F K(){return v[1]-v[0];}
    FUN F J(F r,F c,bool inf){return inf?v[3]-v[2]-c*K():v[2]-v[1]-r*K();}
    FUN F P(F r,F e,F c,bool inf){return inf?v[2]-v[1]-r*K():v[3]-v[2]-c*K()-e*J(r,c,false);}
};
struct Q {
    F r,e,u,v,a,b,c,pf,gap,f,t;
    bool inf;
    V X,T,E;
    FUN Q(U R,U A,U G,const U* it):r(R),e(A),u(r+1),v(u+G),
        a(it[r.x]),b(it[u.x]),c(it[v.x]),gap(G),f(it[(r+gap).x]),t(it[G]),inf(A==p){
        X[1]=1;X[2]=u;X[3]=v;
        if(!inf){
            T[2]=1;T[3]=e+1;
            E[3]=1;
        }else{
            T[3]=1;E[2]=1;E[3]=1;
        }
        pf=it[(t.sq()-b.sq()*f.sq()+a.sq()*c.sq()).x];
    }
    FUN V masses(F h){
        // Solve A m=h-X by skew inversion.
        F y=h-F(1),z=h-u,l=h-v;
        V m;
        m[0]=(-t.sq()*y+f.sq()*z-a.sq()*l)*pf;
        m[1]=(t.sq()*h-c.sq()*z+b.sq()*l)*pf;
        m[2]=(-f.sq()*h+c.sq()*y-l)*pf;
        m[3]=(a.sq()*h-b.sq()*y+z)*pf;
        return m;
    }
""" +s[s.index('    template<int'):]
    s=s.replace('(l==1?(k==2?a:b):F(1))','(l==1?(k==2?a:f):t)')
    s=s.replace('.J(r)', '.J(r,gap,inf)').replace('.P(r,e)', '.P(r,e,gap,inf)')
    s=s.replace('if(!h.nz()) return 1;', 'if(gap.x==1 && (h*2-v).x==0) return 1;')
    s=s.replace('Q q(k/p+1,k%p,it);',r"""U l=k/(p+1);
    Q q(l%(p-1)+1,k%(p+1),l/(p-1)+1,it);
    if(!q.u.nz()||!q.v.nz()||!q.f.nz()){o[0]=8;return;}""")
    s=s.replace('for(U i=0;i<n;i++)solve', '#pragma omp parallel for schedule(static)\n    for(U i=0;i<n;i++)solve')
    return s
