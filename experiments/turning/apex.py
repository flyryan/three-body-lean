"""Extend the private raw-volume proof to weight eight, retaining all coefficient variables.

The optional input contains the mixed terms before setting either clock to one.
The checked identity is always the full formal recurrence in Lean.
"""
import sys,json,math,re,hashlib
from pathlib import Path
from collections import defaultdict
root=Path(__file__).resolve().parent
dest=root/'LineApex'
dest.mkdir(exist_ok=True)
ribbon=root/'LineRibbon'
def save(name,data):
    (dest/(name+'.lean')).write_text(data.strip()+'\n')
for name in ('Indices','Step','Extract'):
    s=(ribbon/(name+'.lean')).read_text().replace('LineRibbon','LineApex')
    s=s.replace('Order ten needs all mixed monomials of cost at most seven','Order eleven needs all mixed monomials of cost at most eight')
    s=s.replace('54,64,72,96,128]', '54,64,72,81,96,108,128,144,192,256]').replace('.gcd 3456','.gcd 20736')
    if name=='Indices':
        s=s.replace('def reduce (M : ℕ→Expr) (a : Expr) := rat 1 a.den * collect M a.terms',"/-! Add projected terms in pairs to keep intermediate lists short.\nEach pass preserves the value for every environment. -/\n\ndef unite (x y : Expr) : Expr :=\n  if x.den=y.den then ⟨merge x.terms y.terms,x.den,x.live⟩ else x+y\n\ndef baseSum : List Expr → Expr\n  | [] => 0\n  | a::l => a + baseSum l\n\ndef join : List Expr → List Expr\n  | a::b::l => unite a b :: join l\n  | l => l\n\ndef total : ℕ → List Expr → Expr\n  | 0,l => baseSum l\n  | n+1,l => total n (join l)\n\nlemma unite_val (E : Env) (x y : Expr) :\n    val E (unite x y)=val E x+val E y := by\n  unfold unite\n  split\n  · rename_i h\n    simp only [LineJet.Expr.val,value_merge,h,add_div]\n  · exact eval_add ..\n\nlemma base_join (E : Env) (l : List Expr) :\n    val E (baseSum (join l))=val E (baseSum l) := by\n  induction l using join.induct with\n  | case1 a b l ih =>\n    rw [join,baseSum,baseSum,baseSum,eval_add,unite_val,ih,eval_add,eval_add,add_assoc]\n  | case2 v h =>\n    match v with\n    | [] => rfl\n    | [_] => rfl\n    | a::b::l => exact False.elim (h a b l rfl)\n\nlemma total_val (E : Env) (n : ℕ) (l : List Expr) :\n    val E (total n l)=val E (baseSum l) := by\n  induction n generalizing l with\n  | zero => rfl\n  | succ n ih => rw [total,ih,base_join]\n\ndef node (M : ℕ→Expr) (x : ℕ × ℤ) :=\n  integer x.2 * atom (leaveKey x.1) * M (takeKey x.1)\n\ndef gather (M : ℕ→Expr) (t : Terms) := total 9 (t.map (node M))\n\nlemma gather_val (E : Env) (M : ℕ→Expr) (t : Terms) :\n    val E (gather M t)=val E (collect M t) := by\n  rw [gather,total_val]\n  induction t with\n  | nil => rfl\n  | cons z t ih =>\n    rcases z with ⟨k,c⟩\n    rw [List.map_cons,baseSum,eval_add,ih,collect,eval_add]\n    rfl\n\ndef reduce (M : ℕ→Expr) (a : Expr) := rat 1 a.den * gather M a.terms")
        s=s.replace('eval_rat,Int.cast_one,result','eval_rat,Int.cast_one,gather_val,result')
    save(name,s)
if len(sys.argv)==2:
    data=json.loads(Path(sys.argv[1]).read_text())
else:
    s=(root/'review/elimination-probes/eleven.py').read_text().split('import json')[0]
    e={};exec(s,e)
    q,v,_=e['projected']()
    data=[[int(c.p),int(c.q),[x for x,i in zip(v,exp) for _ in range(i)]] for exp,c in q[11].to_dict().items()]
assert len(data)==348
new=[(0,4),(2,3),(4,2),(6,1),(8,0)]
extra=[281,283,293,307,311,313,317,331,337,347,349,353,359,367,373]
slots=['first','second','third']
old=(ribbon/'Table.lean').read_text()
lookup={f'{"XYZ"[slots.index(c)]}{i}{j}':int(p) for p,i,j,c in re.findall(r'\| (\d+) => m (\d) (\d) \.(\w+)',old)}
lookup['l']=13
def idx(i,j):return 2**i*3**j
def head(imports):
    return 'module\n\n'+''.join('public import '+p+'\n' for p in imports.split())+'''
@[expose] public section
namespace LineApex
noncomputable section
open scoped Matrix Classical
open LineJet LineJet.Expr Finset

'''
end='\nend\n\nend LineApex\n'
table=head('LineApex.Extract LineRibbon.Conclusion')+'''
/-- Only five direction monomials are new. Keep every entry of the
earlier moment table at the same index. -/
def column : ℕ→Row Expr
'''
fetch='def fetch {R : Type} [Zero R] (l : R) (m : LineRibbon.Table R) : ℕ→R\n'
for k,(i,j) in enumerate(new):
    a,b,c=extra[k*3:k*3+3]
    table+=f'  | {idx(i,j)} => triple (atom {a}) (atom {b}) (atom {c})\n'
    for p,slot,q in zip([a,b,c],slots,'XYZ'):
        fetch+=f'  | {p} => m {i} {j} .{slot}\n'
        lookup[f'{q}{i}{j}']=p
table+='  | i => LineRibbon.column i\n\ndef plan : Plan := ⟨atom 5,0,0,atom 7,atom 11,atom 13,column⟩\n\n'
table+=fetch+'  | i => LineRibbon.fetch l m i\n'
table+='''
def assign (s : Data) : Env
  | 5 => s.a
  | 7 => s.wide
  | 11 => s.high
  | i => fetch s.rate (LineRibbon.direct s) i

abbrev Entry := LineRibbon.Entry

'''
table+=old[old.index("def smallKeys"):old.index("lemma read_two")].replace('271,277]','271,277,'+','.join(map(str,extra))+']')
save('Table',table+end)
seeds=(ribbon/'Seeds.lean').read_text()
seeds=seeds.replace('LineRibbon','LineApex').replace('open scoped Matrix Classical','open scoped Matrix Classical\nopen LineRibbon (direct read_two)')
a=seeds.index('  · rw [show 1=')
b=seeds.index('\nlemma includes')
oldparts=re.split(r'(?m)(?=^  · rw \[show )',seeds[a:b])
parts={int(re.search(r'show (\d+)=',x)[1]):x for x in oldparts if x.strip()}
for i,j in new:
    n=idx(i,j)
    parts[n]=f'''  · rw [show {n}=2^{i}*3^{j} by decide,read_two]
    change Pure (assign s) (column {n} c) (direct s {i} {j} c)
    cases c
'''+''.join(f'    · exact letter _ {lookup[f"{q}{i}{j}"]} (by decide)\n' for q in 'XYZ')
assert len(parts)==25
seeds=re.sub(r'(?m)^  rcases h with rfl.*$',"  rcases h with "+"|".join(["rfl"]*len(parts)),seeds[:a])+''.join(parts[k].rstrip()+'\n' for k in sorted(parts))+seeds[b:]
seeds=seeds.replace('1500000','3500000').replace('e.exactAt','Entry.exactAt e')
save('Seeds',seeds)
D=math.lcm(*(b for a,b,z in data))
assert D==73156608000
forms=defaultdict(list)
for a,b,z in data:
    c,u,w=z.count('a'),z.count('r')-1,z.count('w')
    assert c==7-2*(u+w) and c>=1
    letters=sorted(lookup[k] for k in z if k not in ('a','r','w'))
    assert sum(p>=61 for p in letters)<=u
    forms[(u,w)].append((a*(D//b),letters))
assert len(forms)==9
body=head('LineApex.Table')+'''
open LineRibbon (Form clk vert trans term)

/-- The common positive integer is the least common denominator.
Integer lists are read as signed coefficients and monomials. -/
'''
def line(x):
    n,L=x
    return f'({n},['+','.join(map(str,L))+'])'
for key,L in sorted(forms.items()):
    i,j=key
    body+=f'def t{i}{j} : Form := [\n  '+',\n  '.join(','.join(line(x) for x in sorted(L)[k:k+4]) for k in range(0,len(L),4))+']\n\n'
body+='def formula := clk * trans * (\n  '+' +\n  '.join(f'term t{i}{j} {i} * clk^{6-2*(i+j)} * vert^{j}' for i,j in sorted(forms)) + ')\n'
save('Data',body+end)
machine=head('LineApex.Data')+f'''
/-- Check the edge keys as well as the signed determinant. -/
def certify := (endpoint plan 8).ok &&
  zeroTest (integer {D} * volumeRow plan 8 - formula)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
theorem certificate : certify=true := by decide +kernel
'''
save('Check',machine+end)
print(D,[(a,b,len(z)) for (a,b),z in sorted(forms.items())])
