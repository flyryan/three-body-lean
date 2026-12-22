// Independent criterion in the rationally parametrized variables
// u=d+h, u^-1=d-h, a=m_endpoint/m_middle.
#include <cstdint>
#include <cstdlib>
using U=uint32_t;
static constexpr U p=8191u;
using Wide=unsigned long long;
static U inv[p];
extern "C" void reference(U const *out,U n,U start,Wide* c) {
    inv[1]=1;
    for(U j=2;j<p;j++)inv[j]=p-(p/j)*inv[p%j]%p;
    U last=0,h2=0,d2=0,v=0,w=0;
    bool allowed=false;
    for(U i=0;i<n;++i) {
        U id=i+start,u=1+id/(p-1),a=1+id%(p-1),M=(2*a+1)%p;
        if(last!=u){
            U d=((u+inv[u])*4096)%p,h=((u+p-inv[u])*4096)%p;
            d2=d*d%p; h2=h*h%p;
            allowed=d2&&h2&&d2!=4;
            // raw (+) is K a²/M [h² - 2(M²-h²)/u²].
            // raw (-) is minus this with u replaced by u^-1.
            U cube=d2*d%p;
            v=16*inv[cube*cube%p]%p;
            w=u*u%p;
            last=u;
        }
        if(!M||!allowed) {
            if(out[i]!=(1u<<31))c[0]++;
            c[1]++;continue;
        }
        U det=(M*M+p-h2)%p;
        U mult=v*a%p*a%p*inv[M]%p;
        U x=mult*(h2+2*p-2*(det*inv[w]%p))%p;
        U y=mult*(2*(det*w%p)+p-h2)%p;
        U z=out[i];
        c[0]+=((z&8191u)!=x)||(((z>>13)&8191u)!=y)||((z>>29&1u)!=(det==0));
        c[2]+=x==0;c[3]+=y==0;c[4]+=det==0;
        c[5]+=(z>>26)&1u;c[6]+=(z>>27)&1u;c[7]+=(z>>28)&1u;
        c[8]+=(z>>30)&1u;c[9]+=(z>>31)&1u;
        c[10]+=(x!=y);c[11]+=(x+y)%p==0;
    }
}
