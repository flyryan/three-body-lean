// Finite-time diagnostic for equal-mass regularized Jacobi motion.
// Numerical convergence test only. This code is NOT part of the Lean proof.
#include <array>
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <string>

// x=C-B=(a+i b)^2, y=A-(B+C)/2=(X,Y), dt/ds=|x|.
// (c,d)=d(a,b)/ds, (P,Q)=dy/dt. h is inner specific energy.
// j is integrated independently of the algebraic 2(a d-b c) readout.
namespace {
using Real = long double;
constexpr int cap=40;
struct Series {
    Real c[cap+1];
    Real& operator[](int n) { return c[n]; }
    Real operator[](int n) const { return c[n]; }
    Real at(int N, Real s) const {
        Real q=c[N];
        for (int i=N-1;i>=0;--i) q=q*s+c[i];
        return q;
    }
};

inline Real product(const Series &x,const Series &y,int n) {
    Real z=0;
    for(int j=0;j<=n;++j) z+=x[j]*y[n-j];
    return z;
}
// b=a^(-3/2).  Two a b' plus three b a' vanishes identically.
inline Real invcube(const Series &a,const Series &b,int n) {
    if (n==0) return 1/(a[0]*std::sqrt(a[0]));
    Real z=0;
    for(int j=1;j<=n;++j) z-=(2*n+j)*a[j]*b[n-j];
    return z/(2*n*a[0]);
}
struct Data {
    Real a,b,c,d,X,Y,P,Q,h,t,j;
    Real radius() const {return a*a+b*b;}
    Real dot() const {return a*c+b*d;}
    Real turn() const {return 2*(a*d-b*c);}
    Real range() const {return std::hypot(X,Y);}
    Real energy() const {
        Real x=a*a-b*b,y=2*a*b;
        return h/2+(P*P+Q*Q)/3-1/std::hypot(X-x/2,Y-y/2)-1/std::hypot(X+x/2,Y+y/2);
    }
    Real relation() const {return c*c+d*d-1-h*radius()/2;}
};

struct Local {
    Series a,b,c,d,X,Y,P,Q,h,t,j;
    Data eval(int N,Real s) const {
        return {a.at(N,s),b.at(N,s),c.at(N,s),d.at(N,s),X.at(N,s),Y.at(N,s),
                P.at(N,s),Q.at(N,s),h.at(N,s),t.at(N,s),j.at(N,s)};
    }
    void prepare(Data z,int N) {
        a[0]=z.a;b[0]=z.b;c[0]=z.c;d[0]=z.d;
        X[0]=z.X;Y[0]=z.Y;P[0]=z.P;Q[0]=z.Q;
        h[0]=z.h;t[0]=z.t;j[0]=z.j;
        Series r,x,y,DX,DY,dm,dp,f,g,df,sf,F,G,ra,rb,torque,gx,gy;
        for(int n=0;n<N;++n) {
            const int m=n+1;
            const Real l=1/Real(m);
            Real aa=product(a,a,n),bb=product(b,b,n);
            r[n]=aa+bb; x[n]=aa-bb; y[n]=2*product(a,b,n);
            const Real B=product(X,X,n)+product(Y,Y,n)+product(r,r,n)/4;
            const Real C=product(X,x,n)+product(Y,y,n);
            dm[n]=B-C; dp[n]=B+C;
            f[n]=invcube(dm,f,n);g[n]=invcube(dp,g,n);
            df[n]=f[n]-g[n];sf[n]=f[n]+g[n];
            F[n]=product(X,df,n)-product(x,sf,n)/2;
            G[n]=product(Y,df,n)-product(y,sf,n)/2;
            gx[n]=product(X,sf,n)-product(x,df,n)/2;
            gy[n]=product(Y,sf,n)-product(y,df,n)/2;
            DX[n]=product(a,c,n)-product(b,d,n);
            DY[n]=product(a,d,n)+product(b,c,n);
            ra[n]=product(a,F,n)+product(b,G,n);
            rb[n]=product(a,G,n)-product(b,F,n);
            torque[n]=product(x,G,n)-product(y,F,n);
            a[m]=l*c[n]; b[m]=l*d[n];
            c[m]=l/2*(product(h,a,n)+product(r,ra,n));
            d[m]=l/2*(product(h,b,n)+product(r,rb,n));
            X[m]=l*product(r,P,n);Y[m]=l*product(r,Q,n);
            P[m]=-1.5L*l*product(r,gx,n);Q[m]=-1.5L*l*product(r,gy,n);
            h[m]=2*l*(product(DX,F,n)+product(DY,G,n));
            t[m]=l*r[n]; j[m]=l*product(r,torque,n);
        }
    }
    Data minimum(int N,Real step) const {
        Real left=0,right=step;
        for(int i=0;i<75;++i) {
            Real t=(left+right)/2;
            if(t==left || t==right) break;
            Data v=eval(N,t);
            if (v.dot()<0) left=t; else right=t;
        }
        return eval(N,(left+right)/2);
    }
};

void run(Real p,Real k,int N,Real step,int last,int first) {
    Data z{1,0,0,k/2,300,400,3*p/5,4*p/5,-2+k*k/2,0,k};
    const Real E=z.energy();
    Real de=0, dj=0, dr=0;
    int passes=0,changes=0,imin=-1;
    Real prev=k,best=2,time=0;
    Local P;
    while(passes<=last) {
        P.prepare(z,N);
        Data w=P.eval(N,step);
        if(!(std::isfinite(w.t)&&w.t>z.t && w.t<2*(last+1)+1))
            throw std::runtime_error("bad step");
        if(z.dot()<0 && w.dot()>=0) {
            Data a=P.minimum(N,step);
            Real j=a.turn(),r=j*j/(2+std::sqrt(4+2*a.h*j*j));
            if (j>0 && prev<=0) ++changes;
            if (r<best) {best=r;imin=passes;time=a.t;}
            if(passes>=first) std::printf("%d %.18Lg %.18Lg %.18Lg %.18Lg %.18Lg %.18Lg %.18Lg\n",
                passes,a.t,a.range(),j,a.j,r,a.h,a.radius());
            prev=j;
            ++passes;
        }
        de=std::max(de,std::abs(E-w.energy()));
        dj=std::max(dj,std::abs(w.j-w.turn()));
        dr=std::max(dr,std::abs(w.relation()));
        z=w;
    }
    std::fprintf(stderr,"p=%.14Lg k=%.14Lg N=%d step=%.9Lg passes=%d changes=%d closest=%d t=%.14Lg r=%.14Lg dE=%.3Lg dj=%.3Lg dr=%.3Lg\n",
        p,k,N,step,passes,changes,imin,time,best,de,dj,dr);
}
}

int main(int argc,char **argv) {
    if(argc!=6&&argc!=7) {
        std::fprintf(stderr,"p k order step last [rows|rows:FIRST]\n");
        return 2;
    }
    const Real p=std::stold(argv[1]),k=std::stold(argv[2]),step=std::stold(argv[4]);
    const int N=std::stoi(argv[3]),last=std::stoi(argv[5]);
    if(!(p>=1&&p<=1.000001L&&std::abs(k)<1e-5L&&N>=18&&N<=cap&&
        step>=0.05L&&step<=0.6L&&last>0&&last<=50000)) return 2;
    int first=last+1;
    if(argc==7) {
        const std::string mode(argv[6]);
        if(mode=="rows") first=0;
        else if(mode.compare(0,5,"rows:")==0) first=std::stoi(mode.substr(5));
        else return 2;
        if(first<0 || first>last) return 2;
    }
    run(p,k,N,step,last,first);
}
