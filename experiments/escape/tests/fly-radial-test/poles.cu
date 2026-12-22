// Direct pairwise radial evaluation of the derivative at three different poles.
// All outputs use the same normalization z = x+y = 1, middle mass = 1.
// Bits 0..53 store six field elements. The rest are controls.
#ifdef __CUDACC__
#define FD __device__ __forceinline__
#else
#define FD inline
#endif
typedef unsigned long long Wide;
typedef unsigned U;
static constexpr U P=499;
struct F {
    U v;
    FD F(U a=0):v(a%P){}
    FD F operator+(F b)const{return F(v+b.v);}
    FD F operator-(F b)const{return F(v+P-b.v);}
    FD F operator*(F b)const{return F(v*b.v);}
    FD F sq()const{return (*this)*(*this);}
    FD F cube()const{return sq()*(*this);}
    FD F inv()const{
        F z(1),t=*this;
        for(U n=P-2;n;n>>=1){if(n&1)z=z*t;t=t.sq();}
        return z;
    }
};
struct W { F v,x,y; };
FD W sub(W a,W b){return {a.v-b.v,a.x-b.x,a.y-b.y};}
FD W scal(W a,F f){return {a.v*f,a.x*f,a.y*f};}
struct Edge {F d, t, inv, w, p, q;};
FD W local(Edge a, Edge b, F u, F v) {
    // The local variable is T_i. For the other edge T_j=T_i+gap.
    F inv=(b.t-a.t).inv();
    F jet1=F(0)-inv.sq(),jet2=inv.cube(),other1=F(0)-F(2)*jet2;
    // u and v are signed coefficients for the two forces.
    F L=a.w*a.inv.cube()*u*b.inv.cube();
    F R=b.w*b.inv.cube()*v*a.inv.cube();
    F len=(L*b.d)*jet1+(R*a.d)*inv.sq();
    F K=L*F(125)*other1-R*a.d*b.inv*jet2;
    F H=R*F(125)*other1-L*b.d*a.inv*jet2;
    return {len,K*b.p+H*a.p,K*b.q+H*a.q};
}
FD Wide solve(U id){
    F x(2+id/((P-1)*(P-1))), y=F(1)-x;
    F a(1+(id/(P-1))%(P-1)), c(1+id%(P-1));
    F b(1),z(1),O;
    if((a+b+c).v==0)return 1ull<<63;
    F ix=x.inv(),iy=y.inv();
    // Compute the accelerations of particles at distinct collinear tips.
    F a1=b*ix.sq()+c;
    F a2=c*iy.sq()-a*ix.sq();
    F a3=O-a-b*iy.sq();
    F t1=(a2-a1)*ix,t2=(a3-a2)*iy,t3=a3-a1;
    F delta=t2-t1;
    if(!delta.v)return 1ull<<62;
    // Project by y times the AB difference minus x times BC.
    Edge X{x,t1,ix,y*(a+b)+x*a,b,O};
    Edge Y{y,t2,iy,O-y*c-x*(b+c),O,b};
    Edge Z{z,t3,z,y*c-x*a,b,b};
    W xy=local(X,Y,O-c,O-a), yz=local(Y,Z,a,b), zx=local(Z,X,b,c);
    F f=(x*y*delta).cube();
    W s=scal(sub(yz,xy),f), r=scal(sub(zx,xy),f);
    F ia=delta.inv(),t=O-r.v*ia,u=O-s.v*ia;
    Wide out=Wide(s.x.v)|(Wide(s.y.v)<<9)|(Wide(r.x.v)<<18)|(Wide(r.y.v)<<27)|
       (Wide(t.v)<<36)|(Wide(u.v)<<45);
    if((s.x*r.y-r.x*s.y).v==0)out|=1ull<<54;
    if(!t.v&&!u.v)out|=1ull<<55;
    if(!s.x.v&&!s.y.v&&!r.x.v&&!r.y.v)out|=1ull<<56;
    F j1=a*(b*x+c),j2=c*(b*y+a);
    if(!(s.x*j2-s.y*j1).v&&!(r.x*j2-r.y*j1).v)out|=1ull<<57;
    // Wrong longitudinal derivative with an additional inverse gap.
    F badxy=(O-X.w*(O-c)*y*ix+Y.w*(O-a)*x*iy);
    F badyz=(O-Y.w*a*iy+Z.w*b*y)*x;
    F badzx=(O-Z.w*b*x+X.w*c*ix)*y;
    if((badxy-badyz).v==u.v&&(badxy-badzx).v==t.v)out|=1ull<<58;
    return out;
}
#ifdef __CUDACC__
extern "C" __global__ void run(Wide* a,U n){
    U i=blockIdx.x*blockDim.x+threadIdx.x;
    if(i<n)a[i]=solve((U)a[i]);
}
#else
extern "C" void cpu(Wide* a,U n,U threads){
    #pragma omp parallel for num_threads(threads) schedule(static)
    for(U i=0;i<n;i++)a[i]=solve((U)a[i]);
}
extern "C" void fill(Wide* a,U n,U start){for(U i=0;i<n;i++)a[i]=i+start;}
#endif
