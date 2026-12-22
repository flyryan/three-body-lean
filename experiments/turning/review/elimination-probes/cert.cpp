// Independent CPU check. Compute the determinant by a one-row fraction-free
// elimination in v. Evaluate the claimed coefficient list in r, with a
// forward radix-two transform using a different ordering and primitive root.
#include <algorithm>
#include <vector>
#include <cstdint>
#include <cassert>
#include <cstring>
#include <cstdio>
#include <utility>
#include <omp.h>
using u=uint32_t;
using l=uint64_t;
struct Ring {
  u p,negInv,o;
  explicit Ring(u q):p(q) {
    assert(3<q && q<(1u<<30) && q%2);
    u z=1;
    for(int j=0;j<5;j++) z*=2-q*z;
    assert(q*z==1);
    negInv=-z;
    o=(l(1)<<32)%p;
  }
  inline u add(u x,u y)const{u z=x+y;return z>=p?z-p:z;}
  inline u sub(u x,u y)const{return x<y?(x+p-y):x-y;}
  inline u mul(u x,u y)const{
    l t=l(x)*y;
    u z=(t+l(u(t)*negInv)*p)>>32;
    return z>=p?z-p:z;
  }
  inline u conv(u x)const{return l(x)*o%p;}
  u pow(u x,u d)const{
    u a=o;while(d){if(d&1)a=mul(a,x);x=mul(x,x);d>>=1;}return a;
  }
  // In homogeneous degrees d>=e, Res(A,B)=(-1)^e Res(bA-ax^(d-e)B,B) / b^(e-1)
  // after dropping the cancelled top slot. A lost leading term of B instead
  // contributes exactly the leading term of A. Do not invert a pivot.
  bool match(u *a,int d,u*b,int e,u expected)const{
    u left=o,right=expected;
    bool negative=false;
    while(d>0 && e>0){
      if(d<e){std::swap(a,b);std::swap(d,e);negative^=d&e&1;}
      u h=a[d],k=b[e];
      if(k==0){
        if(!h)return expected==0;
        left=mul(h,left);e--;
        continue;
      }
      for(int j=0;j<d-e;j++)a[j]=mul(k,a[j]);
      for(int j=d-e;j<d;j++)a[j]=sub(mul(k,a[j]),mul(h,b[j-d+e]));
      right=mul(right,pow(k,e-1));
      negative^=e&1;
      d--;
    }
    left=mul(left,pow(e?*a:*b,d+e));
    if(negative)left=sub(0,left);
    return left==right;
  }
};
extern "C" int certify(u q,int n,int a,int b,int width,u*coeff,u*ans){
  const Ring f(q);
  assert(a>0 && b>0 && a<=40 && b<=40 && width<n && n>0 && (q-1)%n==0 && (n&(n-1))==0);
  for(int i=0;i<n;i++)assert(ans[i]<q);
  u w;
  for(u j=137;;j++){
    w=f.pow(f.conv(j),(q-1)/n);
    if(f.pow(w,n/2)==q-f.o)break;
    assert(j<q);
  }
  int m=a+b+2;
  std::vector<u> tw(n),tables((m+1)*n),rev(n);
  tw[0]=f.o;
  for(int i=1;i<n;i++){tw[i]=f.mul(tw[i-1],w); rev[i]=rev[i/2]/2+(i%2)*(n/2);}
  assert(f.mul(tw[n-1],w)==f.o);
  #pragma omp parallel for schedule(static)
  for(int k=0;k<=m;k++){
    u *t=&tables[k*n];
    int size=k==m?n:width;
    u *src=k==m?ans:coeff+k*width;
    for(int i=0;i<size;i++)t[rev[i]]=f.conv(src[i]);
    for(int step=1;step<n;step*=2){
      int inc=n/(step*2);
      for(int r=0;r<n;r+=step*2)
        for(int i=0;i<step;i++){
          u x=t[r+i],y=f.mul(t[r+i+step],tw[inc*i]);
          t[r+i]=f.add(x,y);
          t[r+i+step]=f.sub(x,y);
        }
    }
  }
  int bad=0;
  #pragma omp parallel for schedule(static) reduction(+:bad)
  for(int i=0;i<n;i++){
    u A[41],B[41];
    for(int j=0;j<=a;j++)A[j]=tables[j*n+i];
    for(int j=0;j<=b;j++)B[j]=tables[(a+1+j)*n+i];
    if(!f.match(A,a,B,b,tables[m*n+i]))bad++;
  }
  return bad;
}
