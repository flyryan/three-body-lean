// Independent, floating-point check of each predicted turning time.
// Cartesian Newton equations. ds/dt = |C-B|^(-3/2). No root variables.
// The Lean proof does not read this output.
#include <algorithm>
#include <array>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <stdexcept>
#include <vector>
using Vec=std::array<double,3>;
Vec operator+(Vec x,Vec y) { return {x[0]+y[0],x[1]+y[1],x[2]+y[2]}; }
Vec operator*(double a,Vec x) { return {a*x[0],a*x[1],a*x[2]}; }
Vec operator-(Vec x,Vec y) { return x+(-1.)*y; }
double dot(Vec x,Vec y) { return x[0]*y[0]+x[1]*y[1]+x[2]*y[2]; }
double norm(Vec x) { return std::sqrt(dot(x,x)); }
Vec pull(Vec x) { return (1./(norm(x)*dot(x,x)))*x; }

struct State {
    Vec x,y,u,v;
    double t;
};
State operator+(State a,State b) { return {a.x+b.x,a.y+b.y,a.u+b.u,a.v+b.v,a.t+b.t}; }
State operator*(double m,State a) { return {m*a.x,m*a.y,m*a.u,m*a.v,m*a.t}; }
State operator-(State a,State b) { return a+(-1.)*b; }

State field(State a) {
    Vec AB=pull(a.y+(85./162.)*a.x), AC=pull(a.y-(77./162.)*a.x), CB=pull(a.x);
    Vec A=(-77.)*AB-85.*AC, B=36.*AB+85.*CB, C=36.*AC-77.*CB;
    double dt=std::sqrt(norm(a.x)*dot(a.x,a.x));
    return dt*State{a.u,a.v,C-B,A-(1./162.)*(77.*B+85.*C),1.};
}

// Centered kinetic energy minus the positive binding function.
double energy(State a) {
    return (77.*85./324.)*dot(a.u,a.u)+(36.*162./396.)*dot(a.v,a.v)
        -6545./norm(a.x)-2772./norm(a.y+(85./162.)*a.x)-3060./norm(a.y-(77./162.)*a.x);
}

// Extrapolate the even-power errors of the modified midpoint method.
State step(State y,double H) {
    constexpr int p=6;
    std::array<State,p> prev{};
    for(int i=1;i<=p;i++) {
        int n=2*i;
        double h=H/n;
        State a=y,b=y+h*field(y);
        for(int j=1;j<n;j++) {
            State c=a+(2*h)*field(b);
            a=b; b=c;
        }
        State val=0.5*(a+b+h*field(b));
        for(int j=1;j<i;j++) {
            double z=double(i)/(i-j);
            State w=val+(1./(z*z-1.))*(val-prev[j-1]);
            prev[j-1]=val;
            val=w;
        }
        prev[i-1]=val;
    }
    return prev.back();
}

const double pi=std::acos(-1.);
double target(int i) { return 67.+(-0.231326-0.22884+(i+1)*pi)/0.7921; }
struct Hit { double t,r; };
bool accepted(int i,Hit x) {
    return std::abs(x.t-target(i))<1.21 &&
           (i%2 ? 12.37<x.r && x.r<12.96 : 1./324.<x.r && x.r<0.295);
}
void require(bool b,const char* msg) {if(!b) throw std::runtime_error(msg);}

std::vector<Hit> run(State a,double h) {
    double maxdt=0.,low=1.,lowMax=0.,high=0.,highMin=14.,E0=energy(a),dE=0.;
    const double dates[]={98.15,100.,102.11,193.34,197.30,200.};
    const double thresholds[]={12.32,9.4,-5.1,11.69,-8.7,9.0};
    int N=0, ix=0;
    std::cout<<"r at 6 dates =";
    std::vector<Hit> events;
    while(a.t<200.) {
        State b=step(a,h);
        require(a.t<b.t,"physical clock");
        while(ix<6 && b.t>=dates[ix]) {
            double lo=0.,hi=h;
            for(int k=0;k<48;k++) {
                double m=(lo+hi)/2.;
                if(step(a,m).t<dates[ix])lo=m;else hi=m;
            }
            State c=step(a,(lo+hi)/2.);
            const double v=norm(c.x),q=thresholds[ix++];
            std::cout<<" "<<v;
            require(std::abs(c.t-dates[ix-1])<1.e-9 &&
                    std::copysign(v,q)>q && v<12.96 && v>1./324.,"date");
        }
        double da=dot(a.x,a.u),db=dot(b.x,b.u);
        if((da>0.)!=(db>0.)) {
            double lo=0.,hi=h;
            for(int k=0;k<43;k++) {
                double m=(lo+hi)/2.;
                State c=step(a,m);
                if ((dot(c.x,c.u)>0.)==(da>0.))lo=m;else hi=m;
            }
            State c=step(a,(lo+hi)/2.);
            if(c.t<=200.) {
                Hit v{c.t,norm(c.x)};
                int i=static_cast<int>(events.size());
                require((da>0.)==(i%2==1),"order");
                require(accepted(i,v),"time or gap");
                require(!accepted(i+1,v) && !accepted(i,Hit{v.t+3.0,v.r}) &&
                        !accepted(i,Hit{v.t,0.75}),"damaged table entry");
                maxdt=std::max(maxdt,std::abs(v.t-target(i)));
                if(i%2==0) {low=std::min(low,v.r); lowMax=std::max(lowMax,v.r);}
                else {high=std::max(high,v.r); highMin=std::min(highMin,v.r);}
                events.push_back(v);
            }
        }
        dE=std::max(dE,std::abs(energy(b)-E0));
        a=b;
        require(++N<2000000,"step budget");
    }
    std::cout<<"\n";require(ix==6,"dates");
    require(events.size()==33,"count");
    std::cout<<"h="<<h<<" steps="<<N<<" peaks="<<events.size()/2
        <<" valleys="<<(events.size()+1)/2<<" max_time_error="<<maxdt
        <<" low=["<<low<<","<<lowMax<<"] high=["<<highMin<<","<<high<<"]"
        <<" last_low_time="<<events.back().t<<" energy_drift="<<dE<<"\n";
    return events;
}

Vec read(){ Vec x{}; require(bool(std::cin>>x[0]>>x[1]>>x[2]),"input");return x; }
Vec rotate(Vec x) {return {0.6*x[0]-0.8*x[2],x[1],0.8*x[0]+0.6*x[2]};}
int main(){
    std::cout<<std::setprecision(12);
    Vec A=read(), B=read(), C=read(), U=read(), V=read(), W=read();
    State a{C-B,A-(1./162.)*(77.*B+85.*C),W-V,U-(1./162.)*(77.*V+85.*W),67.};
    require(std::abs(energy(a)+2772./85.+3060./77.+6545./36.)<0.02,"mass, sign or scale");
    require(dot(a.x,a.u)<0.,"initial radial sign");
    auto ref=run(a,0.01);
    for(double h:{0.008,0.006}){
        State s=a;
        if(h==0.006)s={rotate(a.x),rotate(a.y),rotate(a.u),rotate(a.v),a.t};
        auto next=run(s,h);
        double dt=0.,dr=0.;
        for(unsigned i=0;i<ref.size();i++) {
            dt=std::max(dt,std::abs(ref[i].t-next[i].t));
            dr=std::max(dr,std::abs(ref[i].r-next[i].r));
        }
        std::cout<<"largest change dt="<<dt<<" dr="<<dr<<"\n";
        require(dt<0.0001 && dr<0.00005,"refinement");
        ref=next;
    }
    for(int i=0;i<6;i++){
        State z=a;
        for(int j=0;j<3;j++) {
            const double d=(i%3==j ? 0.000099 : 0.)*(i<3?1.:-1.);
            z.x[j]+=2*d; z.y[j]+= (1.-8./162.)*d;
            z.u[j]-=2*d; z.v[j]-=(1.-8./162.)*d;
        }
        run(z,0.006);
    }
    std::cout<<"PASS 33 events on each of three meshes and six changes to the state and 99 rejected changes per mesh.\n";
}
