#include <cstdlib>
#include <initializer_list>
#include "batch.cu"
int main(int argc, char** argv){
    const int N=atoi(argv[1]);
    struct Stats{int n=0;D low=-1.e90,hi=1.e90,x[8],y[8];};
    Stats acc[256];
    unsigned f=0;
    for(int i=0;i<N;i++) for(int j=0;j<N;j++){
        D r=1.431831618*(i+0.5)/N,t=(2.*j+1.-N)/N,e=t/(r*(1.-fabs(t)));
        U out[2];D y[24]={};
        Chart c;
        c.calc(r,e,out,y);
        for(int idx=0;idx<2;idx++) {
            const D* z=y+12*idx;
            if(!(z[2]>0&&z[3]>0))continue;
            const U code=out[idx]&255;
            D w=-z[6]/z[5];
            if(code<64||code>=96)f++;
            for (auto k : {int(0),int(code&28),int((code&28)+(t<0?32:64))}) {
                Stats& s=acc[k];s.n++;
                D v[8]={r,t,z[0],z[2],z[3],z[5],z[6],z[9]};
                if(z[5]<0&&w>s.low){s.low=w;for(int m=0;m<8;m++)s.x[m]=v[m];}
                if(z[5]>0&&w<s.hi){s.hi=w;for(int m=0;m<8;m++)s.y[m]=v[m];}
            }
        }
    }
    printf("bad %d\n",f);
    for(int i=0;i<255;i++)if(acc[i].n){
        auto s=acc[i];
        printf("group %d n=%d lo=%.10g hi=%.10g\n",i,s.n,s.low,s.hi);
        if(s.low>-1.e80){for(auto v:s.x)printf(" %.5g",v);puts("");}
        if(s.hi<1.e80){for(auto v:s.y)printf(" %.5g",v);puts("");}
    }
    return 0;
}
