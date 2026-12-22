// A Sylvester determinant in v, its coefficients obtained by evaluation in r.
// Zero leading coefficients in the fibre must not shorten the intended matrix.
#ifdef __CUDACC_RTC__
#define UFN __device__ __forceinline__
#define ENTRY extern "C" __global__
#define LOOP(name,count) unsigned name=blockIdx.x*blockDim.x+threadIdx.x;if(name>=count)return;
#else
#define UFN inline
#define ENTRY extern "C"
#define LOOP(name,count) _Pragma("omp parallel for schedule(static)") for (unsigned name=0;name<count;name++)
#endif
#ifndef DA
#define DA 23
#define DB 24
#define NS 14
#define WIDTH 512
#endif
using U=unsigned;
using L=unsigned long long;
constexpr U N=1u<<NS,Q=N+4,M=DA+DB+2,DMAX=(DA>=DB?DA:DB)+1;
struct Field{
    U p;
    L inv;
    UFN explicit Field(const U*x):p(x[0]),inv((L(x[2])<<32)+x[1]){}
    UFN U add(U a,U b)const{return a+b>=p?a+b-p:a+b;}
    UFN U sub(U a,U b)const{return a<b?a+p-b:a-b;}
    UFN U neg(U a)const{return a?p-a:0;}
    UFN U mul(U a,U b)const{
        L c=L(a)*b;
#ifdef __CUDACC_RTC__
        U d=U(__umul64hi(c,inv));
#else
        U d=U((__uint128_t(c)*inv)>>64);
#endif
        U r=U(c)-d*p;
        return r<p?r:r-p;
    }
    UFN U pow(U a,U n)const{
        U s=1;
        for(;n;n>>=1){
            if(n&1)s=mul(a,s);
            a=mul(a,a);
        }
        return s;
    }
    UFN U res(U *a,U *b,int d,int e)const{
        // First account for the common point at infinity, if present.
        if(!a[d]&&!b[e])return 0;
        U s=1;
        if(!a[d]){
            int i=d;
            while(i>=0&&!a[i])i--;
            if(i<0)return 0;
            s=pow(b[e],d-i);
            if((d-i)&e&1)s=neg(s);
            d=i;
        }else if(!b[e]){
            int j=e;
            while(j>=0&&!b[j])j--;
            if(j<0)return 0;
            s=pow(a[d],e-j);
            e=j;
        }
        if(d<e){
            if(d&e&1)s=neg(s);
            U*q=a;a=b;b=q;int j=e;e=d;d=j;
        }
        for(;e>0;){
            U lc=b[e];
            U v=pow(lc,p-2);
            for(int i=d;i>=e;i--){
                U f=mul(a[i],v);
                for(int j=0;j<e;j++)a[i-e+j]=sub(a[i-e+j],mul(f,b[j]));
            }
            int c=e-1;
            while(c>=0&&!a[c])c--;
            if(c<0)return 0;
            if(d&e&1)s=neg(s);
            s=mul(s,d-c==2?mul(lc,lc):pow(lc,d-c));
            U*q=a;a=b;b=q;
            d=e;e=c;
        }
        return mul(s,pow(b[0],d));
    }
};
ENTRY void fillgrid(const U *b,U *f,U count){
    LOOP(i,count){
        U j=i&(N-1);
        f[i]=j<WIDTH?b[(i>>NS)*WIDTH+j]:0;
    }
}
ENTRY void forward(const U *params,U *f,U count,U shift){
    LOOP(i,count){
        const U*par=params+Q*((i>>(NS-1))/M);
        Field F(par);
        U h=1u<<shift;
        U j=i&(h-1), k=2*i-j;
        U u=f[k],v=f[k+h];
        f[k]=F.add(u,v);
        f[k+h]=F.mul(F.sub(u,v),par[4+(j<<(NS-shift-1))]);
    }
}
ENTRY void resultants(const U* params,const U* f,U* dest,U count){
    LOOP(i,count){
        U a[DMAX],b[DMAX];
        U n=i>>NS;
        U k=n*N*M+(i&(N-1));
        #pragma unroll
        for(U j=0;j<=DA;j++)a[j]=f[k+N*j];
        #pragma unroll
        for(U j=0;j<=DB;j++)b[j]=f[k+N*(DA+1+j)];
        Field F(params+Q*n);
        dest[i]=F.res(a,b,DA,DB);
    }
}
ENTRY void inverse(const U*params,U *z,U count,U shift){
    LOOP(i,count){
        const U*par=params+Q*(i>>(NS-1));
        Field F(par);
        U h=1u<<shift;
        U j=i&(h-1),k=2*i-j;
        U u=z[k],v=F.mul(z[k+h],par[4+((N-(j<<(NS-shift-1)))&(N-1))]);
        z[k]=F.add(u,v);z[k+h]=F.sub(u,v);
        if(shift==NS-1){
            z[k]=F.mul(z[k],par[3]);
            z[k+h]=F.mul(z[k+h],par[3]);
        }
    }
}
