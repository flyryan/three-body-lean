"""Specialize the integer-moment evaluator at a prime, including orders nine and ten."""
import json
from pathlib import Path

def higher(prime):
    rows=json.loads(Path('rows.json').read_text())
    source=Path("Survey.cu").read_text()
    used={v for row in rows.values() for _,_,xs in row for v in xs if len(v)==3}
    body=['F invP=it[P.x],V0=Z.J(r),U0=Z.K();']
    for ij in sorted({v[1:] for v in used}):
        a,b=ij
        body.append(f'V q{ij}=moment<{a},{b}>(m,Y,Z);')
        body.append(f'F Z{ij}=q{ij}.P(r,e)*invP;')
        if 'Y'+ij in used or 'X'+ij in used:
            body.append(f'F Y{ij}=q{ij}.J(r)-V0*Z{ij};')
        if 'X'+ij in used:
            body.append(f'F X{ij}=q{ij}.K()-pitch*Y{ij}-U0*Z{ij};')
    def test(n,flag=None):
        terms=[]
        for num,den,xs in rows[str(n)]:
            if flag and flag not in xs:continue
            if flag:xs=[t for t in xs if t!=flag]
            if n==7 and not flag and 'r' in xs or n==8 and not flag and 'w' in xs: continue
            a=num*pow(den,-1,prime)%prime
            terms.append('*'.join([f'F({a})']+[{'r':'R0','w':'W0'}.get(t,t) for t in xs]))
        return '+\n     '.join(terms)
    body.extend([
        f'F b7={test(7)}, c7={test(7,"r")};',
        f'F b8w={test(8,"w")};',
        f'if(({test(6)}).nz() || (b8w*480+Y20).nz())return 99;',
        'o[9]=b7.x;',
        'if(!c7.nz())return b7.nz()?9:10;',
        'F R0=-b7*F(it[c7.x]);',
        'o[5]=R0.x;',
        'if(!R0.nz())return 11;',
        f'F b8={test(8)};',
        'o[9]=b8.x;',
        'if(!b8w.nz())return b8.nz()?12:13;',
        'F W0=-b8*F(it[b8w.x]);',
        'o[6]=W0.x;',
        'if(!W0.nz())return 14;',
        f'F d9={test(9)};',
        'o[7]=d9.x;',
        f'F d10={test(10)};',
        'o[8]=d10.x;',
        'return d9.nz()?(d10.nz()?15:16):(d10.nz()?17:18);'
    ])
    source=source.replace('        if(!A.nz()||!D.nz())return 4+(!A.nz()?1:0)+(!D.nz()?2:0);','')
    source=source.replace('STRIDE=20','STRIDE=23').replace('o[10]=q.branch','o[12]=q.branch').replace('it,o+11','it,o+13')
    source=source.replace('        MORE','\n    '.join(body))
    return '#define EXTEND\n'+source
