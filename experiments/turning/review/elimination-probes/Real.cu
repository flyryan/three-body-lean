// Two real scales on the reversal line. The force direction W completes X,T.
#ifdef __CUDACC_RTC__
#define F __device__ __forceinline__
#else
#include <cmath>
#define F inline
#endif
using D=double;
using U=unsigned;
struct V {
    D x[4];
    F D& operator[](int k){return x[k];}
    F D K(){return (x[1]-x[0]+x[3]-x[2])*0.5;}
    F D J(D r){return x[2]-x[1]-r*K();}
    F D P(D r,D e){return (x[1]-x[0]-x[3]+x[2])*0.5-e*J(r);}
};
template<int n> F D pw(D a){
    if constexpr(n==0)return 1.;
    else if constexpr(n==1)return a;
    else return a*pw<n-1>(a);
}
struct Chart {
    V X,T,L,m;
    D r,e;
    template<int a,int b> F V mom(V Y,V Z){
        V W={};
        #pragma unroll
        for(int i=0;i<4;i++){
            #pragma unroll
            for(int j=i+1;j<4;j++){
                D gap=i==0?X[j]:((i==1&&j==2)?r:(j==3&&i==1?1+r:1.));
                D t=1./gap;
                D f=t*t*pw<a>((Y[j]-Y[i])*t)*pw<b>((Z[j]-Z[i])*t);
                W[i]+=m[j]*f;
                W[j]-=m[i]*f;
            }
        }
        return W;
    }
    F U one(D h,D m0,D b0,D m1,D b1,D* values){
        m=V{m0+h*b0,m1+h*b1,m1-h*b1,m0-h*b0};
        if(!(m[0]>0&&m[1]>0&&m[2]>0&&m[3]>0&&h>0))return 0;
        V M=mom<1,0>(T,L),Q=mom<2,0>(T,L);
        D P=M.P(r,e);
        if(P==0)return 2;
        D pitch=-Q.P(r,e)/(2.*P);
        V Y={}, Z={};
        #pragma unroll
        for(int i=0;i<4;i++){
            Y[i]=T[i]+pitch*X[i];
            Z[i]=M[i]-pitch*X[i];
        }
        D V0=Z.J(r),U0=Z.K();
        //GENERATED_MOMENTS
        if(c7==0||c8==0)return 3;
        D R0=-j7/c7;
        D W0=-(j8+k8*R0)/c8;
        D asix=fabs(res6)/(fabs(Y20)+fabs(Z11)+1.e-30);
        U st=4+(P>0?1:0)+(c7>0?2:0)+(Y20>0?4:0);
        if(values==nullptr && !(R0>0&&W0>0))return 32+st+(R0>0?8:0)+(W0>0?16:0);
        //TESTS
        if(values!=nullptr){
            values[0]=h;values[1]=pitch;values[2]=R0;values[3]=W0;
            values[4]=res6;values[5]=d9;values[6]=d10;
            values[7]=u9;values[8]=u10;values[9]=P;values[10]=c7;values[11]=c8;
        }
        D dist=fmax(fabs(d9)/u9,fabs(d10)/u10);
        U score=dist>0.999999?16777215U:U(dist*16777215.);
        return 64+((st-4)*4)+(d9>0?1:0)+(d10>0?2:0)+(asix>1.e-8?32:0)+(score<<8);
    }
    F void calc(D a,D y,U* dst,D* results){
        r=a;
        e=y;
        X=V{0.,1.,1.+r,2.+r};T=V{0.,e,1.+e,1.};L=V{0.,1.,1.,0.};
        //GENERATED_SITES
        D A=e*(g12+e*e*g32),B=g01+e*e*g21,C=e*(g10+e*e*g30);
        D disc=B*B-4.*A*C;
        dst[0]=dst[1]=0;
        if(!(disc>0.))return;
        D q=-0.5*(B+(B>0?sqrt(disc):-sqrt(disc)));
        if(q==0.)return;
        int id=B>0.?0:1;
        if(A!=0) dst[id]=one(q/A,m0,b0,m1,b1,results?results+12*id:nullptr);
        dst[1-id]=one(C/q,m0,b0,m1,b1,results?results+12*(1-id):nullptr);
    }
};
F void point(U k,U* out,U n,D lo,D hi,D yo,D yi){
    D r=lo+(hi-lo)*(double(k/n)+0.5)/n,t=yo+(yi-yo)*(double(k%n)+0.5)/n;
    Chart q;
    q.calc(r,t/(r*(1.-fabs(t))),out+2*k,nullptr);
}
#ifdef __CUDACC_RTC__
extern "C" __global__ void look(U* out,U n,D lo,D hi,D yo,D yi){
    U k=blockIdx.x*blockDim.x+threadIdx.x;
    if(k<n*n)point(k,out,n,lo,hi,yo,yi);
}
#else
extern "C" void look(U* out,U n,D lo,D hi,D yo,D yi){
    #pragma omp parallel for schedule(static)
    for(U k=0;k<n*n;k++)point(k,out,n,lo,hi,yo,yi);
}
extern "C" void get(D r,D e,U* out,D* results){Chart q;q.calc(r,e,out,results);}
#endif
