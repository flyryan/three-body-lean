"""Separate certificate in one prime and a single elimination per residual r factor.
Run in an isolated directory on the lab. Only read data with the supplied hashes.
"""
from pathlib import Path
from flint import fmpz_poly as ZZ,fmpq_poly as QQ,nmod_poly as FP,nmod_mpoly_ctx as MC,ctx,fmpz
from math import comb,prod
import sys,hashlib,time,json
ctx.threads=1
root=Path(__import__('os').environ['RESULTS'])
HASHES="fb599cacec7a72dbd4584826ac8a5bc4eab2f3eae19d4cab5fe62c9033f3c480  mirror01/sites.json\nb55c73f0d9c3c09b3072c9083b8877510a5d5b588c807ef96133818581676f69  mirror01/rows.json\n40ebe3138d09bb52900c1840a14ec9974a6fcea301b9902350942560a339c9a6  mirror01/rows11.json\n578480dbb1fe822a58ca08f2ffb06bcc93dd6ad1d05004b5fb4a1af3dc6f19ad  mirror01/G.json\nf29e5c0384f8a671441a1663e79e5bf4441434c007b4fa3fd2a99046bdbd209e  mirror01/P.json\na6b91827ee7c263d96bb54646f4a83e6ad2da2c1e56ee9c1a43e1aa03ca17b24  mirror01/K.json\n388b33f324a367e798926c0d165e0ca4a1e6c00ebb1923ddb33d8eedf0891d64  mirror01/B.json\n576fae68dc2f2f67757fd2be4c684a974484ed2354cfaccbc12dbf64940b96be  mirror01/H.json\n3224b0a07354bf73a195124f4d5a315ce7cbd08c335885a44e05c87e9a521240  mirror01/D.json\n10fbdaa3952c59fdcb80b76cdb4f559291700ed6ce1ea17d953d0a8a8559003d  mirror01/V.json\ne218751ec58dbb9b65484b49ad5cf016ff74f025e1bc1ffd815f77f1b6cb4434  mirror01/linear.json\n6f3b476bd055c8d1f4d7f4f7251c6fc04300e7672958fc5b4811d295ef3f44cf  mirror01/rigid.json\n162fe138e9d0c7265f270de7a6bca9a55862be12b2d7d8150db1cab6ec44f63d  mirror01/critical.json\nd2036d3f3333e6d44ef740ce4e77cf786d5995ae1407f01fd532121bfe6bd35f  mirror01/J9.json\n003529e22e5d3c7f1259b39a5cbe71a2bbe584eb19f982d0ce5ebb7778be1f51  mirror01/J11.json\n8658286b1916fc0b902afb4382c97b9f2f64e759fd2a1e90110954b76e995893  mirror01/rot-J9-0.json\n8d2e6256b4f967c191bf17852310b0bd5697b5a8e2ae3f4c953d7d5291d03273  mirror01/rot-linear-0.json\n8d2e6256b4f967c191bf17852310b0bd5697b5a8e2ae3f4c953d7d5291d03273  mirror01/rot-J10-1.json\n0e182567aa1f574384cf1c67c5054d639490eda7e24e03ed4bd494c7977af8b6  mirror01/rot-J11-0.json\n08aaffc1da90e16048fbfb1bac0e10234ad270767cef7e9c372d1e5a16d6bd8e  mirror01/rot-rigid.json\n17b1d834e3634cadc7afc328660c055be57a7366313265b6543aa0f595b17410  mirror01/rot-critical.json\n3bab79bb633b4f06d869ad5aa1cbb67966d489d00553f64bacdf37eeb7ecbac8  syl02/full.bin\n74ced9718b334dc8f3fa5f81f5951fa90c51675cfedf15b7130b88f4bdf08a4b  syl02/exact.hex\nf12203c5f77c06f006ff9717105a2fb4fbb85657324484c7437b704b6edbf3f2  syl02/primitive.hex\ne8275613f511df2359cd335a8f23f5ef0eda296f1ad2f46861e75a58bef98211  syl04/full.bin\n70a78f61104517e0314159e15e29208eaf97813145840ccf02e0745c15d58128  syl04/exact.hex\n1031aab6c498f86034fa2df132e3d8aad49d84713523e69b9b02f9e52e3e54bf  syl04/primitive.hex\n95d8dc6bcad2b1af59ca6615a45a0633546d2f0f7ce34cad4f58947ae4d945d4  syl04/common.hex\n54d0c083fc9ec3c4823fe6b3c38ac9f0626cd981ff803af0b08e4fa4ad141dc5  syl04/part4x0.hex\nbfcad4d4e2c8452a8d90a0756cd07e6ab1addb6330272f5be3af49ec1b58d49a  syl04/part4x1.hex\n6f2e9e74ba208dc42d060f007d8a869b52a97fafbe5eb26d4554f846ca7c8363  syl04/part4x2.hex\nbbcf86c06ac7c00877e3d0496aee204abe6d84e45d55be682af6d612b8c1df77  syl04/part4x3.hex\n5ec5b013d0307b9a4a4e7b2dac0eda010196f8588293b3eaf69eacd541108151  syl04/isolation.json\n"
anchors={p:h for h,p in (s.split() for s in HASHES.splitlines() if s)}
def file(k):
    b=(root/k).read_bytes()
    assert hashlib.sha256(b).hexdigest()==anchors[k],k
    return b
def Z(k):
    return ZZ([int(i,16) for i in file('syl04/'+k+'.hex').splitlines()])
def univar(f):
    assert f
    p=[0]*(max(m[0] for m in f)+1)
    for (i,j),c in f.items():
        assert not j
        p[i]=int(c)
    return FP(p,prime)
def columns(tag):
    d=json.loads(file('mirror01/rot-'+tag+'.json'))
    ar=[[0]*(max(x[0] for x in d)+1) for _ in range(max(x[1] for x in d)+1)]
    for i,j,k,c in d:
        assert k==0 and ar[j][i]==0 and c
        ar[j][i]=c
    return [ZZ(a) for a in ar]
def convert(col,M,loss):
    n=M.degree()
    # Change coordinates before specialization. Use translate then discard vanishing low orders.
    if n not in (14,15):return col
    assert n!=14 or M.leading_coefficient()==1
    x=ZZ([0,1]); u=x*x if n==14 else ZZ([]); b=(x+2)**2 if n==14 else ZZ([1])
    R=QQ(M)
    def mod(z):
        t=QQ(z)%R
        return [c for c in t]
    xx=[z*b**(len(col)-1-i) for i,z in enumerate(col)]
    s=[mod(sum((c*comb(i,k)*u**(i-k) for i,c in enumerate(xx) if i>=k),ZZ([]))) for k in range(len(col))]
    assert s[loss] and all(not d for d in s[:loss]) and s[-1]
    return [QQ(v) for v in s[loss:]]
def mred(c):
    if isinstance(c,int):return c%prime
    a,b=int(c.p),int(c.q)
    return a*pow(b,-1,prime)%prime
def multi(L):
    return C.from_dict({(i,j):int(a) for j,p in enumerate(L) for i,a in enumerate(p) if a})
def check(polys,M):
    n=M.degree()
    S=FP([int(c)%prime for c in M],prime)
    assert S.degree()==n
    def reduce(z):return FP([mred(k) for k in QQ(z)],prime)%S
    L=[]
    for j,col in enumerate(polys):
        loss=[2,2,3,0,0][j]
        data=convert(col,M,loss)
        a=[reduce(x) for x in data]
        if not j:assert a[-1].gcd(S)==FP([1],prime)
        if n in (14,15):
            # Deliberately shift the retained orders down by one power to recreate the shared root.
            print('head',n,j,a[0].degree(),a[-1].degree(),flush=True);assert loss and a[0]
        L.append(multi(a))
    F=L[0]
    assert F.degrees()[1]==21+(2 if n>15 else 0)
    # One linear combination, with independently chosen weights and no inversions in the quotient.
    H=sum((x*(j+2)**3 for j,x in enumerate(L[1:])),F*0)
    start=time.monotonic()
    g=F.resultant(H,1)
    G=univar(g.to_dict())
    assert G.gcd(S)==FP([1],prime)
    print('PASS',n,'single resultant',tuple(map(int,F.degrees())),tuple(map(int,H.degrees())),
          'coprime modulo',prime,'seconds',round(time.monotonic()-start,3),flush=True)
    x,t=C.gens()
    if n<16:assert not (t*F).resultant(t*H,1)
    else:
        a,b=L[0:2]
        raw=univar(a.resultant(b,1).to_dict())
        assert raw%S==FP([],prime)
    return True
if __name__=='__main__':
    prime=int(sys.argv[1]);assert fmpz(prime).is_prime()
    C=MC.get(['r','v'],prime)
    data=[columns(k) for k in ['J9-0','linear-0','J11-0','rigid','critical']]
    common=Z('common')
    a,b,c,d=[Z('part4x'+str(j)) for j in range(4)]
    content,bits=common.factor_squarefree()
    parts={i:p for p,i in bits}
    assert len(parts)==len(bits)
    assert prod(t**j for j,t in parts.items())*content==common
    assert a*b*c*d==parts[4]
    assert all(all(i>=0 for i in z) and z for z in [a,c]+[t for i,t in parts.items() if i not in (1,4,8)])
    for m in [b,parts[8],parts[1],d]:
        assert not common%m
        check(data[:3] if m.degree()<16 else data,m)
    print('PASS reduction and omitted-equation controls')
