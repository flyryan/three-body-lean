from pathlib import Path
import json
def source():
    sites=json.loads(Path("sites.json").read_text())
    terms=json.loads(Path("rows.json").read_text())
    src=Path("Real.cu").read_text()
    def poly(cs):
        s=f'({float(cs[0])})'
        for c in cs[1:]:s=f'({s}*r+({float(c)}))'
        return s
    mass=[f'D {k}={poly(sites[k][0])}/{poly(sites[k][1])};' for k in ['m0','b0','m1','b1']]
    mass+=[f'D g{k}={poly(c)};' for k,c in sites['G'].items()]
    body=[]
    used={t for row in terms.values() for a,b,xs in row for t in xs if len(t)>1}
    for ij in sorted({t[1:] for t in used}):
        a,b=ij
        body.append(f'V q{ij}=mom<{a},{b}>(Y,Z);D Z{ij}=q{ij}.P(r,e)/P;')
        if 'Y'+ij in used or 'X'+ij in used:body.append(f'D Y{ij}=q{ij}.J(r)-V0*Z{ij};')
        if 'X'+ij in used:body.append(f'D X{ij}=q{ij}.K()-U0*Z{ij}-pitch*Y{ij};')
    late=[]
    for i in [6,7,8,9,10]:
        parts={}
        for a,b,xs in terms[str(i)]:
            mask=''.join(x for x in xs if len(x)==1) if i<9 else None
            term='*'.join([f'({a/b!r})']+[{'r':'R0','w':'W0'}.get(t,t) for t in xs if i>=9 or len(t)>1])
            parts.setdefault(mask,[]).append(term)
        if i<=8:
            for mask,xs in parts.items():
                key={(6,''):'res6',(7,''):'j7',(7,'r'):'c7',(8,''):'j8',(8,'r'):'k8',(8,'w'):'c8'}[i,mask]
                body.append(f'D {key}='+'+'.join(xs)+';')
        else:
            late.append(f'D d{i}=0.,u{i}=0.;')
            late.extend('{ D v='+x+f'; d{i}+=v;u{i}+=fabs(v);}}' for x in parts[None])
    return src.replace('//GENERATED_SITES','\n'.join(mass)).replace('//GENERATED_MOMENTS','\n'.join(body)).replace('//TESTS','\n'.join(late))

# These diagnostics deliberately retain the complete arrays.
# A corner sign change is a request for an exact check, never a conclusion.
statistics=r'''
#include <cstdio>
extern "C" void scan(U* out,U n){
    unsigned long count[256]={};
    U loc[256]={},score[256]={};
    unsigned active=0,cross=0,wide=0,bad=0;
    for (U k=0;k<256;k++)score[k]=~0u;
    for (U i=0;i<2*n*n;i++){
        U k=out[i]&255;
        count[k]++;
        if(k<64)continue;
        active++;
        if(k>=96)bad++;
        if(out[i]>>8<score[k]){loc[k]=i;score[k]=out[i]>>8;}
        if(i/(2*n)==n-1||i/2%n==n-1) continue;
        U m1=0,m2=0,npos=0,nstable=0;
        for(U a=0;a<2;a++)for(U b=0;b<2;b++){
            U j=out[i+a*2*n+2*b]&255;
            if(j<64||j>=96)continue;
            if(((j^k)&28)==0)nstable++;
            npos++;
            m1|=1<<(j&1);m2|=1<<((j>>1)&1);
        }
        if(m1==3&&m2==3){
            wide++;
            if(nstable==4){
                cross++;
                if(cross<100)printf("box %u %u %u %u\n",i/2/n,i/2%n,i%2,k);
            }
        }
    }
    for(U k=1;k<256;k++)if(count[k])printf("row %u %lu %u %u %u %u\n",k,count[k],score[k],loc[k]/2/n,loc[k]/2%n,loc[k]%2);
    printf("summary %u %u %u %u %u\n",n,active,bad,wide,cross);
    fflush(stdout);
}
'''
if __name__=='__main__':
    Path('batch.cu').write_text(source()+'\n#ifndef __CUDACC_RTC__\n'+statistics+'\n#endif\n')
