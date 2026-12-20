// Numerical control only. Read three positions then three velocities at 72,
// each as x y z, from the center of the rational endpoint enclosure.
// This deliberately follows all the motions that the proof skips.
// Double precision, fixed regularized-time steps, no interval arithmetic.
#include <algorithm>
#include <array>
#include <cmath>
#include <complex>
#include <iomanip>
#include <iostream>
#include <stdexcept>
using C=std::complex<double>;
using std::conj;
double dot(C a,C b){return std::real(conj(a)*b);}
C pull(C a){return a/(std::norm(a)*std::abs(a));}
struct S{
    C z,w,y,v;
    double e,t;
    S operator+(S a) const{return {z+a.z,w+a.w,y+a.y,v+a.v,e+a.e,t+a.t};}
    S operator*(double b) const{return {z*b,w*b,y*b,v*b,e*b,t*b};}
};
S rhs(S a){
    // x=C-B=z², y=A-(4B+5C)/9, dt/ds=|x|, z_s=w.
    C x=a.z*a.z;
    C b=pull(a.y+5./9.*x), c=pull(a.y-4./9.*x);
    C F=3.*(c-b);
    double r=std::norm(a.z);
    return {a.w,(a.e*a.z+r*conj(a.z)*F)/2.,r*a.v,
        -(12./9.)*r*(4.*b+5.*c),2*dot(a.z*a.w,F),r};
}
S step(S a,double h){
    auto u=rhs(a);
    auto v=rhs(a+u*(h/2));
    auto w=rhs(a+v*(h/2));
    auto f=rhs(a+w*h);
    return a+(u+v*2+w*2+f)*(h/6);
}
C vec(){
    double x,y,z;
    if(!(std::cin>>x>>y>>z)||z!=0)throw std::runtime_error("expected planar triples");
    return {x,y};
}
S init(){
    C A=vec(), B=vec(), D=vec(), Av=vec(), Bv=vec(), Dv=vec();
    C x=D-B,u=Dv-Bv,y=A-(4.*B+5.*D)/9.,v=Av-(4.*Bv+5.*Dv)/9.;
    C z=std::sqrt(x);
    return {z,conj(z)*u/2.,y,v,std::norm(u)/2.-9./std::abs(x),72.};
}
double defect(S a){return 2*std::norm(a.w)-a.e*std::norm(a.z)-9;}
int main(){
    std::cout<<std::setprecision(12);
    S base=init();
    std::array<double,3> times={999.8682,1000.,1000.2983};
    std::array<double,3> previous={0.,0.,0.};
    for(int d:{64,128,256,512,1024}){
        S a=base;
        double h=1./d, maxdefect=0, change=0;
        int steps=0,turns=0;
        std::cout<<"1/"<<d;
        for(unsigned i=0;i<times.size();i++){
            double t=times[i];
            while(true){
                S b=step(a,h);
                if(!(b.t>a.t))throw std::runtime_error("clock failure");
                if(b.t>=t)break;
                if(dot(a.w,a.z)<0 && dot(b.w,b.z)>=0)++turns;
                a=b;
                maxdefect=std::max(maxdefect,std::abs(defect(a)));
                ++steps;
            }
            double left=0.,right=h;
            for(int k=0;k<52;k++){
                double m=(left+right)/2;
                if(step(a,m).t<t)left=m;else right=m;
            }
            S b=step(a,(left+right)/2);
            double r=std::norm(b.z);
            change=std::max(change,std::abs(r-previous[i]));
            previous[i]=r;
            std::cout<<"  "<<r;
        }
        std::cout<<"  sampled_minima="<<turns<<"  steps="<<steps<<"  defect="<<maxdefect;
        if(d!=64)std::cout<<"  change="<<change;
        std::cout<<"\n";
    }
    if(!(previous[0]<.284 && .647<previous[1]&&previous[1]<.803 &&
        1.095<previous[2] &&previous[2]<1.102))return 1;
}
