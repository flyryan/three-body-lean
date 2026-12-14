// Untrusted bivariate Taylor proposal. Only real, integer polynomials are
// submitted to the checker. The FFT and choice of mesh are not assumptions.
#include <gmpxx.h>
#include <array>
#include <algorithm>
#include <vector>
#include <iostream>
#include <stdexcept>
#include <chrono>
#include <utility>

using R = mpf_class;
using I = mpz_class;

struct C {
    R a,b;
    C():a(0),b(0){}
    C(long t):a(t),b(0){}
    C(R x,R y):a(std::move(x)),b(std::move(y)){}
    C operator+(const C& v) const { return {a+v.a,b+v.b}; }
    C operator-(const C& v) const { return {a-v.a,b-v.b}; }
    C operator*(const C& v) const { return {a*v.a-b*v.b,b*v.a+a*v.b}; }
    C operator*(long n) const { return {a*n,b*n}; }
    C operator/(long n) const { return {a/n,b/n}; }
    C inv() const {
        R q=a*a+b*b;
        if(q==0) throw std::runtime_error("zero divisor");
        return {a/q,-b/q};
    }
    C root() const {
        R re=sqrt((sqrt(a*a+b*b)+a)/2);
        if(re==0) throw std::runtime_error("square root branch");
        return {re,b/(2*re)};
    }
    C conj() const { return {a,-b}; }
    C& operator+=(const C& z) { a+=z.a;b+=z.b;return *this; }
    C& operator-=(const C& z) { a-=z.a;b-=z.b;return *this; }
    bool small(const R& t) const { return abs(a)<t && abs(b)<t; }
    void plus(const C& z,const C& w) {
        static R t;
        auto add=[](R &s,const R& x,const R& y,bool sign) {
            mpf_mul(t.get_mpf_t(),x.get_mpf_t(),y.get_mpf_t());
            if(sign) s+=t; else s-=t;
        };
        add(a,z.a,w.a,true);
        add(a,z.b,w.b,false);
        add(b,z.a,w.b,true);
        add(b,z.b,w.a,true);
    }
};
using Row=std::array<C,18>;
using Steps=std::vector<Row>;

std::vector<C> roots(int n) {
    C h(0,1);
    for(int m=4;m<n;m*=2) h=h.root();
    std::vector<C> w(n); w[0]=C(1);
    for(int j=1;j<n;++j) w[j]=w[j-1]*h;
    return w;
}

void dft(std::vector<C>& u,const std::vector<C>& w) {
    const int n=int(u.size());
    for(int i=1,j=0;i<n;++i) {
        int q=n>>1;
        while(j&q){ j^=q; q>>=1; }
        j|=q;
        if(i<j) std::swap(u[i],u[j]);
    }
    for(int L=1;L<n;L*=2){
        int jump=n/(2*L);
        for(int j=0;j<n;j+=2*L){
            for(int m=0,k=0;m<L;++m,k+=jump) {
                C v=k?u[j+m+L]*w[n-k]:u[j+m+L];
                u[j+m+L]=u[j+m]-v;
                u[j+m]+=v;
            }
        }
    }
}

constexpr int A[3]={0,1,0},B[3]={1,2,2},M[3]={3,4,5};
struct Motion {
    std::array<C,9> pos={1,3,0,-2,-1,0,1,-1,0};
    std::array<C,9> vel{};
    explicit Motion(const C& x){
        vel[0]=x/500000;
        vel[2]=x/500;
        vel[3]=(x*(-3))/2000000;
        vel[5]=x/(-250);
        vel[8]=x/500;
    }
    // h is constant in normalized time and varies with the family parameter.
    Steps step(const C& h,int cap,const R& quiet) {
        Steps q(cap+1);
        std::vector<std::array<C,9>> gap(cap+1);
        std::array<C,3> inv{};
        for(int i=0;i<9;++i) {
            q[0][i]=pos[i];
            q[1][i]=vel[i]*h;
        }
        int lows=0;
        for(int n=0;n<=cap;++n) {
            std::array<C,9> acc{};
            for(int f=0;f<3;++f) {
                int a=A[f],b=B[f],d=f+9,v=f+12,w=f+15;
                C z;
                for(int j=0;j<3;++j) {
                    int k=3*f+j;
                    gap[n][k]=q[n][3*b+j]-q[n][3*a+j];
                    for(int l=0;l<(n+1)/2;++l) z.plus(gap[l][k],gap[n-l][k]);
                }
                z=z*2;
                if(!(n&1)) for(int j=0;j<3;++j){
                    const auto& u=gap[n/2][3*f+j];
                    z.plus(u,u);
                }
                if(n==0) {
                    q[n][d]=z.root();
                    inv[f]=q[n][d].inv();
                    q[n][v]=h*inv[f];
                    q[n][w]=q[n][v]*q[n][v]*inv[f];
                } else {
                    C y,u,l,r;
                    for(int i=1;i<n;++i) y.plus(q[i][d],q[n-i][d]);
                    q[n][d]=((z-y)*inv[f])/2;
                    for(int i=1;i<=n;++i) {
                        u.plus(q[i][d],q[n-i][v]);
                        l.plus(q[i][d],q[n-i][w]);
                    }
                    q[n][v]=(u*inv[f])*(-1);
                    for(int i=0;i<=n;++i) r.plus(q[i][v],q[n-i][v]);
                    q[n][w]=(r-l)*inv[f];
                }
                if(n+2<=cap) for(int j=0;j<3;++j) {
                    C f0;
                    for(int i=0;i<=n;++i) f0.plus(q[i][w],gap[n-i][3*f+j]);
                    acc[3*a+j]+=f0*M[b];
                    acc[3*b+j]-=f0*M[a];
                }
            }
            if(n+2<=cap) for(int j=0;j<9;++j)
                q[n+2][j]=acc[j]/((n+1)*(n+2));
            if(n>=12) {
                bool low=true;
                for(auto& x:q[n]) if(!x.small(quiet)){ low=false; break; }
                lows=low?lows+1:0;
                if(lows>=3){
                    q.resize(n+1);
                    break;
                }
            }
        }
        const auto r=h.inv();
        for(int j=0;j<9;++j){
            pos[j]=C();
            vel[j]=C();
            for(int t=int(q.size())-1;t>=0;--t){
                pos[j]+=q[t][j];
                vel[j]+=q[t][j]*t;
            }
            vel[j]=vel[j]*r;
        }
        return q;
    }
};

I nearest(R x) {
    if(x<0) x-=0.5;
    else x+=0.5;
    I y;
    mpz_set_f(y.get_mpz_t(),x.get_mpf_t());
    return y;
}

int main(){
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    int bits,n,maxorder,guard,count;
    if(!(std::cin>>bits>>n>>maxorder>>guard>>count)) return 2;
    if(bits<80||bits>2048||n<8||(n&(n-1))||n>1024||maxorder<10||maxorder>2000||
       guard<24||guard>512||count<1||count>10000) return 2;
    mpf_set_default_prec(bits+guard);
    auto w=roots(n);
    std::vector<Motion> orbits;
    for(int j=0;j<=n/2;++j) orbits.emplace_back(w[j]);
    const R S=R(1)<<bits, quiet=R(1)/(S*(R(1)<<std::min(96,guard/2)));
    std::vector<C> slice(n);
    int largest=0;
    auto t0=std::chrono::steady_clock::now();
    std::cout<<bits<<" "<<count<<"\n";
    for(int m=0;m<count;++m) {
        std::array<I,13> h;
        int label;
        if(!(std::cin>>label)) return 3;
        for(auto& x:h) if(!(std::cin>>x)) return 3;
        std::vector<Steps> data;
        int len=0;
        for(int j=0;j<=n/2;++j){
            C v;
            for(int k=12;k>=0;--k) {
                v=v*w[j];
                v.a+=R(h[k])/S;
            }
            if(v.a<=0) throw std::runtime_error("clock");
            data.emplace_back(orbits[j].step(v,maxorder,quiet));
            len=std::max(len,int(data.back().size()));
        }
        std::cout<<label<<' '<<len;
        for(auto& x:h) std::cout<<' '<<x;
        std::cout<<'\n';
        int high=0;
        std::vector<I> row(n);
        for(int var=0;var<18;++var) for(int l=0;l<len;++l) {
            for(int j=0;j<=n/2;++j){
                slice[j]=l<int(data[j].size())? data[j][l][var]:C();
                if(j && j<n/2) slice[n-j]=slice[j].conj();
            }
            dft(slice,w);
            int pos=0;
            for(int i=n-1;i>=0;--i){
                row[i]=nearest(slice[i].a*S/n);
                if(!pos && row[i]!=0) pos=i;
            }
            high=std::max(high,pos);
            for(int i=0;i<=pos;++i) {
                if(i) std::cout.put(' ');
                std::cout<<row[i].get_str();
            }
            std::cout.put('\n');
        }
        largest=std::max(largest,high);
        if(label || (m+1)%20==0 || m+1==count || high>=n-1 || len>=maxorder){
            const double seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count();
            std::cerr<<m+1<<" label "<<label<<" tdegree "<<len-1<<" xdegree "<<high<<" maxx "
                <<largest<<" elapsed "<<seconds<<std::endl;
        }
    }
}
