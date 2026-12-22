// Closed-form prediction, no particle forces and no Laurent expansion.
typedef unsigned long long Wide;
typedef unsigned U;
static constexpr U p=499;
extern "C" void reference(Wide const* a0,U n,U offset,Wide* count) {
    U inv[p]={};
    inv[1]=1;for(U i=2;i<p;i++)inv[i]=p-(p/i)*inv[p%i]%p;
    for(U i=0;i<n;i++){
        Wide w=a0[i];
        U id=i+offset,x=2+id/((p-1)*(p-1)),y=p+1-x;
        U a=1+(id/(p-1))%(p-1),c=1+id%(p-1);
        if((a+c+1)%p==0){count[0]+=(w!=(1ull<<63));count[1]++;continue;}
        U x2=x*x%p,y2=y*y%p;
        U central;
        // (y*F_AB - x*F_BC)*x² y² = -(1+a)y³ + cx²y - cx²y³
        //                                  - ax y² +(1+c)x³ + ax³y².
        U x3=x2*x%p,y3=y2*y%p;
        central=(7*p*p*p-(a+1)*y3+c*x2*y-c*x2*y3-a*x*y2+(c+1)*x3+a*x3*y2)%p;
        if(!central){count[0]+=(w!=(1ull<<62));count[2]++;continue;}
        U A=c*(a+y)%p,B=a*(c+x)%p,T=(A*y+B*x)%p;
        U j=T*x%p,k=T*y%p;
        U r=(p-T*y%p*inv[x]%p)%p,s=(T+3*p-3*B)%p,t=(3*A+p-T)%p,u=T*x%p*inv[y]%p;
        Wide theory=Wide(r)|(Wide(s)<<9)|(Wide(t)<<18)|(Wide(u)<<27)|(Wide(j)<<36)|(Wide(k)<<45);
        U det=(9*A*B+6*p*p-3*(A+B)*T)%p;
        U spin=(r*A+p*p-s*B)%p+(t*A+p*p-u*B)%p;
        bool loss=det==0,zero=j==0&&k==0,collapse=r+s+t+u==0;
        theory|=Wide(loss)<<54|Wide(zero)<<55|Wide(collapse)<<56|Wide(spin==0)<<57;
        count[0]+=((w&~(1ull<<58))!=theory);
        count[3]+=loss;count[4]+=zero;count[5]+=collapse;count[6]+=(spin==0);
        count[7]+=loss&&zero;
        count[8]+=(w>>58)&1;
        count[9]+=(w>>62)!=0;
        count[10]+=(loss&&A==B);count[11]+=spin==0&&x*y%p!=1;
    }
}
