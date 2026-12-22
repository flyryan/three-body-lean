// Solve the two local inverse series independently. All arithmetic is exact.
// The response is a quadratic in the sum and difference normal perturbations.
// Output packs both residues and four independent checks in 32 bits.
#ifdef __CUDACC__
#define FNC __device__ __forceinline__
#else
#define FNC inline
#endif
typedef unsigned int U;
static const U P=8191u;
struct F {
    U v;
    FNC F(U x=0):v(x%P){}
    FNC F operator+(F b)const{return F(v+b.v);}
    FNC F operator-(F b)const{return F(v+P-b.v);}
    FNC F operator*(F b)const{return F(v*b.v);}
    FNC F sq()const{return (*this)*(*this);}
    FNC F inv()const{
        F a=*this,x(1);
        for(U j=P-2;j;j>>=1){if(j&1)x=x*a;a=a*a;}
        return x;
    }
};
struct J2 {F a,b,c;};
FNC J2 invert(J2 x) {
    F a=x.a.inv(),b=F(0)-a*x.b*a;
    return {a,b,F(0)-a*(x.b*b+x.c*a)};
}
struct Results {F value,symLeft,symRight,changed;};
FNC Results branch(F h,F d,F r,F a,F b,F G,F J) {
    const F half(4096),one(1),two(2),zero;
    // T=h+z. Radius^2=T^2+1. Expand 1/R and 1/(R*(R+T)).
    F r1=h*r.inv(), r2=(one-r1.sq())*half*r.inv();
    J2 invR=invert({r,r1,r2});
    J2 S=invert({r*(r+h),two*h+r+h*r1,one+r1+h*r2});
    F I2=invR.c-h*S.c;
    // At the radial pole dR has no z^-1 contribution: <X_i,(2,0)>=2z.
    // On the first two nonradial edges only the dT term is singular.
    F ds=zero-S.a.sq()*r*(two*a*J)*d.sq().inv();
    F M=a+a+b;
    // Coefficient z^2 of the x-component of the sum of velocity kicks.
    F U3x2=two*b*G*I2;
    // For independent perturbations (e+f,e-f), the third normal is 2e.
    // Keep the z^1 term before multiplying by the radial factor 1/(2*z^2).
    F dU3e1=((a+b)-a)*G*S.b*two;
    F dU3f1=(((a+b)+a)-((a+b)+a))*G*S.b;
    F Ce=dU3e1*half-U3x2, Cf=dU3f1*half;
    // S_i dU_i also contributes via the double pole aJ e/z^2.
    F D1e=(a+b)*G*(ds+a*J*S.b)-a*G*(ds+a*J*S.b)+a*J*Ce;
    F D2e=(a+b)*G*(ds+a*J*S.b)-a*G*(ds+a*J*S.b)+a*J*Ce;
    F D1f=(a+b)*G*ds+a*G*ds+a*J*Cf;
    F D2f=(zero-(a+b)*G*ds)-a*G*ds+a*J*Cf;
    F A=a, B=a*b*h.sq()*M.inv();
    F E=A*(D1e-D2e), L=zero-B*(D1f+D2f);
    F Q=A*(D1f-D2f)-B*(D1e+D2e);
    F altered=Q+two*B*a*J*dU3e1*half;
    return {Q,E,L,altered};
}
FNC U solve(U id){
    F u(1u+id/(P-1u)),a(1u+id%(P-1u)),b(1), G0(8), J(1), half(4096);
    F y=u.inv(), d=half*(u+y),h=half*(u-y), M=a+a+b;
    if(!u.v||!a.v||!h.v||!d.v||!M.v||d.sq().v==4u)return 1u<<31;
    F G=G0*(d.sq()*d).inv();
    Results x=branch(h,d,d,a,b,G,J), z=branch(h,d,F(0)-d,a,b,G,J);
    F target=F(8)*a.sq()*b.sq()*G*J*h.sq()*h*(M*d.sq()).inv();
    F weighted=(h+d).sq()*x.value+(h-d).sq()*z.value;
    F bad=(h+d).sq()*x.changed+(h-d).sq()*z.changed;
    U flags=0;
    if(x.symLeft.v|x.symRight.v|z.symLeft.v|z.symRight.v) flags|=1u<<26;
    if(weighted.v!=target.v||!target.v) flags|=1u<<27;
    if(!x.value.v&&!z.value.v) flags|=1u<<28;
    if(M.sq().v==b.sq().v*h.sq().v%P)flags|=1u<<29;
    if(bad.v==target.v)flags|=1u<<30;
    return flags|x.value.v|(z.value.v<<13);
}
#ifdef __CUDACC__
extern "C" __global__ void run(U *data, U n) {
    U i=blockDim.x*blockIdx.x+threadIdx.x;
    if(i<n)data[i]=solve(data[i]);
}
#else
extern "C" void cpu(U* data,U n,int workers) {
    #pragma omp parallel for num_threads(workers) schedule(static)
    for(U i=0;i<n;++i)data[i]=solve(data[i]);
}
extern "C" void fill(U* data,U n,U start){
    for(U i=0;i<n;i++)data[i]=start+i;
}
#endif
