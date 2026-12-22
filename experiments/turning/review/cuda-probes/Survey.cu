// Exact signed moments for the ordered sites 0,1,1+r,2+r.
// One lane per (r,e). The displacement direction is (0,e,1+e,1).
#ifdef __CUDACC__
#define FUN __device__ __forceinline__
#else
#define FUN inline
#endif
using U=unsigned;
const U p=PRIME;
struct F {
    U x;
    FUN F():x(0) {}
    FUN F(U a):x(a%p) {}
    FUN F operator-()const{return p-x;}
    FUN F operator+(F b)const{return x+b.x;}
    FUN F operator-(F b)const{return x+p-b.x;}
    FUN F operator*(F b)const{return x*b.x;}
    FUN F sq()const{return *this*(*this);}
    FUN bool nz()const{return x!=0;}
};
struct V {
    F v[4];
    FUN F& operator[](int j){return v[j];}
    FUN F K(){return (v[1]-v[0]+v[3]-v[2])*F((p+1)/2);}
    FUN F J(F r){return v[2]-v[1]-r*K();}
    FUN F P(F r,F e){return (v[1]-v[0]-v[3]+v[2])*F((p+1)/2)-e*J(r);}
};
struct Q {
    F r,e,u,v,a,b,c,pf;
    V X,T,E;
    FUN Q(F R,F A,const U* it):r(R),e(A),u(R+1),v(R+2),a(it[r.x]),b(it[u.x]),c(it[v.x]){
        X[1]=1;X[2]=u;X[3]=v;
        T[1]=e;T[2]=e+1;T[3]=1;
        E[1]=E[2]=1;
        pf=it[(F(1)-b.sq().sq()+a.sq()*c.sq()).x];
    }
    FUN V masses(F h){
        // The signed force is (v/2+h)-X; pf holds the inverse Pfaffian.
        F j=h+v*F((p+1)/2),q=b.sq(),s=a.sq(),d=c.sq();
        V m;
        m[0]=((-F(1)+q-s)*j+F(1)-q*u+s*v)*pf;
        m[1]=((F(1)-d+q)*j+d*u-q*v)*pf;
        m[2]=((-q+d-F(1))*j-d+v)*pf;
        m[3]=((s-q+F(1))*j+q-u)*pf;
        return m;
    }
    template<int i,int j> FUN V moment(V m,V y,V z){
        V out;
        for(int l=0;l<3;l++){
            for(int k=l+1;k<4;k++){
                F dx=(l==0?(k==1?F(1):(k==2?b:c)):(l==1?(k==2?a:b):F(1)));
                F dy=(y[k]-y[l])*dx,dz=(z[k]-z[l])*dx;
                F u0=dx.sq();
                for(int q=0;q<i;q++)u0=u0*dy;
                for(int q=0;q<j;q++)u0=u0*dz;
                out[l]=out[l]+m[k]*u0;
                out[k]=out[k]-m[l]*u0;
            }
        }
        return out;
    }
    FUN F sixth(F h){
        V m=masses(h);
        V M=moment<1,0>(m,T,E), H=moment<2,0>(m,T,E);
        F B=F(24)*(moment<0,1>(m,T,E).P(r,e)-1)-F(94)*M.J(r);
        F N=F(35)*H.J(r)-F(24)*(M.K()+moment<1,1>(m,T,E).P(r,e));
        return F(2)*M.P(r,e)*N+H.P(r,e)*B;
    }
    FUN U branch(F h,const U* it,U* o){
        V m=masses(h);
        o[0]=h.x;
        if(!h.nz()) return 1;
        if(!m[0].nz()||!m[1].nz()||!m[2].nz()||!m[3].nz())return 2;
        V M=moment<1,0>(m,T,E), H=moment<2,0>(m,T,E);
        F P=M.P(r,e);
        if(!P.nz())return 3;
        F pitch=-H.P(r,e)*F(it[(P*2).x]);
        V Y,Z;
        for(int i=0;i<4;i++){
            Y[i]=T[i]+pitch*X[i];
            Z[i]=M[i]-pitch*X[i];
        }
        F A=moment<2,0>(m,Y,Z).J(r);
        F D=moment<4,0>(m,Y,Z).P(r,e);
        o[1]=pitch.x;o[2]=P.x;o[3]=A.x;o[4]=D.x;
        if(!A.nz()||!D.nz())return 4+(!A.nz()?1:0)+(!D.nz()?2:0);
#ifdef EXTEND
        MORE
#else
        return 8;
#endif
    }
};
const U STRIDE=20;
FUN void solve(const U* it,const U* sq,U* out,U k){
    U *o=out+k*STRIDE;
    for(int j=0;j<STRIDE;j++)o[j]=0;
    Q q(k/p+1,k%p,it);
    if(!q.pf.nz()){o[0]=1;return;}
    F c=q.sixth(0), u=q.sixth(1), w=q.sixth(p-1);
    F b=(u-w)*F((p+1)/2),a=(u+w)*F((p+1)/2)-c;
    if(!a.nz()){
        if(!b.nz()){o[0]=c.nz()?2:3;return;}
        o[0]=4;
        o[1]=q.branch(-c*F(it[b.x]),it,o+2);
        return;
    }
    U s=sq[(b.sq()-F(4)*a*c).x];
    if(s==p){o[0]=5;return;}
    F j=it[(a*2).x];
    o[0]=s?7:6;
    o[1]=q.branch((F(s)-b)*j,it,o+2);
    if(s)o[10]=q.branch((-F(s)-b)*j,it,o+11);
}
#ifdef __CUDACC__
extern "C" __global__ void survey(const U* it,const U* sq,U* out,U n){
    U i=blockIdx.x*blockDim.x+threadIdx.x;
    if(i<n)solve(it,sq,out,i);
}
#else
extern "C" void survey(const U* it,const U* sq,U* out,U n){
    for(U i=0;i<n;i++)solve(it,sq,out,i);
}
#endif
