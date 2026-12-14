// Use multiple cores to propose the same integer polynomials as ribbon_jets.cpp.
// RunRibbon.lean checks the resulting coefficients independently.
#include <gmpxx.h>
#include <array>
#include <algorithm>
#include <vector>
#include <iostream>
#include <stdexcept>
#include <chrono>
#include <utility>
#include <thread>
#include <atomic>
#include <charconv>
#include <string_view>
#include <string>
#include <limits>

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
};
std::vector<C> roots(int n) {
    C h(0,1);
    for(int m=4;m<n;m*=2) h=h.root();
    std::vector<C> w(n); w[0]=C(1);
    for(int j=1;j<n;++j) w[j]=w[j-1]*h;
    return w;
}

I nearest(R x) {
    if(x<0) x-=0.5;
    else x+=0.5;
    I y;
    mpz_set_f(y.get_mpz_t(),x.get_mpf_t());
    return y;
}


static unsigned work,tail;
static int jobs;

template<class Fn>
void parallel(int count, const Fn& fn) {
    std::atomic<int> next(0);
    auto pool=[&]() {
        for(;;) {
            int j=next.fetch_add(1,std::memory_order_relaxed);
            if(j>=count) return;
            fn(j);
        }
    };
    std::vector<std::thread> workers;
    for(int i=1;i<jobs;++i) workers.emplace_back(pool);
    pool();
    for(auto& w : workers) w.join();
}

static inline void addmul(I& z,const I& a,const I& b) {
    mpz_addmul(z.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());
}
static inline void submul(I& z,const I& a,const I& b) {
    mpz_submul(z.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());
}
struct Z {
    I a,b;
    explicit Z() : a(0),b(0) {}
    Z(I x,I y):a(std::move(x)),b(std::move(y)){}
    explicit Z(const C& c):a(nearest(c.a<<work)),b(nearest(c.b<<work)){}
    C floating() const {return {R(a)>>work,R(b)>>work};}
    Z operator+(const Z& v) const{return {a+v.a,b+v.b};}
    Z operator-(const Z& v) const{return {a-v.a,b-v.b};}
    Z operator*(int n) const{return {a*n,b*n};}
    Z operator>>(unsigned n) const{return {a>>n,b>>n};}
    Z conj() const{return {a,-b};}
    Z& operator+=(const Z& v){a+=v.a;b+=v.b;return *this;}
    Z& operator-=(const Z& v){a-=v.a;b-=v.b;return *this;}
    void plus(const Z& u,const Z& v) {
        addmul(a,u.a,v.a);submul(a,u.b,v.b);
        addmul(b,u.a,v.b);addmul(b,u.b,v.a);
    }
    Z times(const Z& v,unsigned down) const {
        Z z;z.plus(*this,v);
        z.a>>=down;z.b>>=down;
        return z;
    }
    bool small() const {
        return mpz_sizeinbase(a.get_mpz_t(),2)<=tail &&
               mpz_sizeinbase(b.get_mpz_t(),2)<=tail;
    }
};
using Row=std::array<Z,18>;
using Steps=std::vector<Row>;
void dft(std::vector<Z>& u,const std::vector<Z>& w) {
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
                Z v=k?u[j+m+L].times(w[n-k],work):u[j+m+L];
                u[j+m+L]=u[j+m]-v;
                u[j+m]+=v;
            }
        }
    }
}

constexpr int A[3]={0,1,0},B[3]={1,2,2},M[3]={3,4,5};

// All series entries are scaled by 2^work. Convolutions accumulate at
// twice that precision and are shifted once per completed dot product.
// Only reciprocals and the initial square roots use mpf.
struct Motion {
    std::array<Z,9> pos,vel;
    explicit Motion(const C& x){
        const int q0[9]={1,3,0,-2,-1,0,1,-1,0};
        for(int k=0;k<9;++k) pos[k]=Z(I(q0[k])<<work,0);
        vel[0]=Z(x/500000);
        vel[2]=Z(x/500);
        vel[3]=Z((x*(-3))/2000000);
        vel[5]=Z(x/(-250));
        vel[8]=Z(x/500);
    }
    Steps step(const C& stepSize,int cap) {
        const Z h(stepSize);
        Steps q(cap+1);
        std::vector<std::array<Z,9>> gap(cap+1);
        std::array<Z,3> inv;
        for(int i=0;i<9;++i) {
            q[0][i]=pos[i];
            q[1][i]=vel[i].times(h,work);
        }
        int lows=0;
        for(int n=0;n<=cap;++n) {
            std::array<Z,9> acc;
            for(int f=0;f<3;++f) {
                int a=A[f],b=B[f],d=f+9,v=f+12,w=f+15;
                Z z;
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
                    C s=(z>>work).floating().root(), r=s.inv();
                    q[n][d]=Z(s);
                    inv[f]=Z(r);
                    q[n][v]=h.times(inv[f],work);
                    q[n][w]=q[n][v].times(q[n][v],work).times(inv[f],work);
                } else {
                    Z y,u,l,r;
                    for(int i=1;i<(n+1)/2;++i) y.plus(q[i][d],q[n-i][d]);
                    y=y*2;
                    if(!(n&1)) y.plus(q[n/2][d],q[n/2][d]);
                    q[n][d]=(z-y).times(inv[f],2*work+1);
                    for(int i=1;i<=n;++i) {
                        u.plus(q[i][d],q[n-i][v]);
                        l.plus(q[i][d],q[n-i][w]);
                    }
                    q[n][v]=(u*(-1)).times(inv[f],2*work);
                    for(int i=0;i<(n+1)/2;++i) r.plus(q[i][v],q[n-i][v]);
                    r=r*2;
                    if(!(n&1)) r.plus(q[n/2][v],q[n/2][v]);
                    q[n][w]=(r-l).times(inv[f],2*work);
                }
                if(n+2<=cap) for(int j=0;j<3;++j) {
                    Z f0;
                    for(int i=0;i<=n;++i) f0.plus(q[i][w],gap[n-i][3*f+j]);
                    acc[3*a+j]+=f0*M[b];
                    acc[3*b+j]-=f0*M[a];
                }
            }
            if(n+2<=cap) for(int j=0;j<9;++j) {
                auto v=acc[j]>>work;
                unsigned long den=(n+1)*(n+2);
                mpz_fdiv_q_ui(v.a.get_mpz_t(),v.a.get_mpz_t(),den);
                mpz_fdiv_q_ui(v.b.get_mpz_t(),v.b.get_mpz_t(),den);
                q[n+2][j]=std::move(v);
            }
            if(n>=12) {
                bool low=true;
                for(const auto& x:q[n]) if(!x.small()){ low=false; break; }
                lows=low?lows+1:0;
                if(lows>=3){
                    q.resize(n+1);
                    break;
                }
            }
        }
        const Z r(stepSize.inv());
        for(int j=0;j<9;++j){
            pos[j]=Z();
            vel[j]=Z();
            for(int t=int(q.size())-1;t>=0;--t){
                pos[j]+=q[t][j];
                vel[j]+=q[t][j]*t;
            }
            vel[j]=vel[j].times(r,work);
        }
        return q;
    }
};

int main(int argc,char **argv) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    jobs = 1;
    if (argc>2) return 2;
    if (argc==2) {
        const std::string_view n(argv[1]);
        const auto end = n.data() + n.size();
        auto parsed = std::from_chars(n.data(),end,jobs);
        if(parsed.ec!=std::errc{} || parsed.ptr!=end || jobs<1 || jobs>16) return 2;
    }
    int bits,n,maxorder,guard,count;
    if(!(std::cin>>bits>>n>>maxorder>>guard>>count)) return 2;
    if(bits<80||bits>2048||n<8||(n&(n-1))||n>1024||maxorder<10||maxorder>2000||
       guard<24||guard>512||count<1||count>10000) return 2;
    work=bits+guard;
    tail=guard-std::min(96,guard/2);
    mpf_set_default_prec(work+32);
    auto w=roots(n);
    std::vector<Z> wz;
    for(const auto& x:w) wz.emplace_back(x);
    std::vector<Motion> orbits;
    for(int j=0;j<=n/2;++j) orbits.emplace_back(w[j]);
    const R S=R(1)<<bits;
    unsigned shift=guard;
    for(int k=n;k>1;k/=2) ++shift;
    const I half=I(1)<<(shift-1);
    int largest=0;
    auto t0=std::chrono::steady_clock::now();
    std::cout<<bits<<" "<<count<<"\n";
    for(int m=0;m<count;++m) {
        std::array<I,13> h;
        int label;
        if(!(std::cin>>label)) return 3;
        for(auto& x:h) if(!(std::cin>>x)) return 3;
        std::vector<Steps> data(n/2+1);
        parallel(n/2+1,[&](int j){
            C v;
            for(int k=12;k>=0;--k) {
                v=v*w[j];
                v.a+=R(h[k])/S;
            }
            if(v.a<=0) throw std::runtime_error("clock");
            data[j]=orbits[j].step(v,maxorder);
        });
        int len=0;
        for(const auto& q:data) len=std::max(len,int(q.size()));
        std::cout<<label<<' '<<len;
        for(const auto& x:h) std::cout<<' '<<x;
        std::cout<<'\n';
        std::array<std::string,18> buffers;
        std::array<int,18> degrees{};
        parallel(18,[&](int var) {
            std::vector<Z> slice(n);
            std::vector<I> row(n);
            auto& b=buffers[var];
            for(int l=0;l<len;++l) {
                for(int j=0;j<=n/2;++j){
                    slice[j]=l<int(data[j].size())?data[j][l][var]:Z();
                    if(j && j<n/2) slice[n-j]=slice[j].conj();
                }
                dft(slice,wz);
                int pos=0;
                for(int i=n-1;i>=0;--i){
                    const I& x=slice[i].a;
                    row[i]=(x+half-(x<0?1:0))>>shift;
                    if(!pos && row[i]!=0) pos=i;
                }
                degrees[var]=std::max(degrees[var],pos);
                for(int i=0;i<=pos;++i) {
                    if(i) b.push_back(' ');
                    b+=row[i].get_str();
                }
                b.push_back('\n');
            }
        });
        const int high=*std::max_element(degrees.begin(),degrees.end());
        for(const auto& b:buffers) std::cout<<b;
        largest=std::max(largest,high);
        if(label || (m+1)%20==0 || m+1==count || high>=n-1 || len>=maxorder) {
            const double seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count();
            std::cerr<<m+1<<" label "<<label<<" tdegree "<<len-1<<" xdegree "<<high<<" maxx "
                <<largest<<" elapsed "<<seconds<<std::endl;
        }
    }
    return 0;
}
