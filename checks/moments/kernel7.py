"""Generate the order seven proof, with row products in individual modules.

The emitted candidate literals need not be trusted. Every value used in
the final inequality is either checked by kernel reduction or derived in
the proof from independently checked data.
"""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"wavekernel"))
import assemble as A

from collections import Counter
from itertools import groupby

def code(rows,limit):
    # An untrusted partition chosen by expected work. A missing monomial,
    # an extra multiplicity, or any nonzero grouped sum fails in Lean.
    frequencies = Counter((n,u) for group in rows for n,line in group for u,q in line)
    tags = {}
    index = count = 0
    for key,x in sorted(frequencies.items()):
        if count and count+x>limit:
            index += 1
            count = 0
        tags[key]=index
        count += x
    def ledger(entries):
        def band(n,line):
            blocks=[]
            for zone,terms in groupby(line,lambda t: tags[n,t[0]]):
                cells=A.listing(['term '+' '.join(map(A.signed,(*u,v.numerator,v.denominator)))
                                 for u,v in terms])
                blocks.append('('+str(zone)+',⟨'+cells+'⟩)')
            return '⟨'+str(n)+','+A.listing(blocks)+'⟩'
        return A.listing([band(n,line) for n,line in entries])
    return ledger,index+1

def linked(operation,pieces):
    if len(pieces)==1: return pieces[0]
    left,right = pieces[:len(pieces)//2],pieces[len(pieces)//2:]
    return '('+operation+' '+linked(operation,left)+' '+linked(operation,right)+')'

def partition(data):
    count = len([s for s in data if s.startswith('L')])
    rows = [data['torque'][1]]+[data['L%d'%i][1] for i in range(count)]
    table, width = code(rows,1560)
    cells=[]
    for i in range(count):
        name = 'Cell%03d'%i
        cells.append(name)
        d = str(i)
        e, items = data['L'+d]
        facts = A.literal('input'+d,data['P'+d])+A.literal('view'+d,data['D'+d])
        facts += f"""def part{d} : Parcel :=
  ⟨linput{d}.series,lview{d}.series,{table(items)},
    {A.signed(e.numerator)}/{e.denominator}⟩

theorem cell{d} : (part{d}).Good conf rates := by
  apply Parcel.check <;> decide +kernel
"""
        A.write(name,'Field ThreeBody.SpaceFlyoutReduceBinder',facts)
    combined = linked('link',['part%d'%i for i in range(count)])
    joined = linked('link_good',['cell%d'%i for i in range(count)])
    facts = f"""def combined := {combined}

theorem all_cells : combined.Good conf rates :=
  {joined}

def gravity : Ledger := {table(rows[0])}
def entries := gravity ++ combined.book

theorem good_force : equal rates.force ⟨body gravity,rates.force.error⟩ = true := by
  decide +kernel

theorem cost_sign : 0 ≤ rates.force.error + combined.cost := by decide +kernel

theorem price : tailCost conf (rates.force.error+combined.cost) ≤ 19/10^17 := by
  decide +kernel
"""
    A.write('Stack',' '.join(cells),facts)
    checks = []
    for i in range(width):
        label = 'Cut%03d'%i
        checks.append(label)
        A.write(label,'Stack',A.bit('check%d'%i,'erased entries %d = true'%i))
    facts = A.bit('no_more','exhausted entries %d = true'%width)
    facts += 'theorem zero : Clean entries 0 :=\n  '+''.join('lower check%d (\n    '%i for i in range(width))
    facts += 'cleared no_more'+')'*width+'\n\n'
    facts += """def loose : Numerical.Formula := ⟨combined.dense,19/10^17⟩

theorem loose_bound : Priced conf loose :=
  from_books dynamics all_cells good_force zero degree cost_sign price
"""
    A.write('Balance',' '.join(checks),facts)

def digest(data):
    from collections import defaultdict
    from fractions import Fraction
    chunks = [k for k in data if k.startswith('L')]
    # The target is an exact rearrangement of the compact evaluations.
    # The intermediate sums fit more comfortably than one global sort.
    def canonical(rows):
        out = defaultdict(lambda: defaultdict(Fraction))
        for n,terms in rows:
            for u,w in terms: out[n][u]+=w
        return [(n,sorted(((u,v) for u,v in out[n].items() if v), reverse=True))
                for n in sorted(out,reverse=True) if any(out[n].values())]
    def subtree(idx):
        pieces = ['part%d'%i for i in idx]
        a = linked('link',pieces)
        rows = [r for i in idx for r in data['D%d'%i][1]]
        if sum(len(ts) for n,ts in rows)<=1470:
            imports = ['Cell%03d'%i for i in idx]+['ThreeBody.SpaceFlyoutReduceDigest']
            pf = f'(View.self ({a}).dense)'
        else:
            l,h = subtree(idx[:len(idx)//2]),subtree(idx[len(idx)//2:])
            imports = [l,h]
            pf = f'(View.join proof{l} proof{h})'
        name = 'View%dT%d'%(idx[0],idx[-1])
        output = A.literal(name,(Fraction(0),canonical(rows)))
        output += f"""theorem proof{name} : View ({a}).dense l{name}.series :=
  {pf}.shrink (by decide +kernel)
"""
        A.write(name,' '.join(imports),output)
        return name
    key=subtree(list(range(len(chunks))))
    facts=f"""def formula : Numerical.Formula := ⟨l{key}.series,19/10^17⟩

theorem bound : Priced conf formula :=
  quoted loose_bound proof{key}
"""
    A.write('Seal','Balance '+key,facts)

def generate(src, dest):
    A.folder = Path(dest)
    A.folder.mkdir(exist_ok=True, parents=True)
    A.prefix = 'WaveSeven'
    A.namespace = 'ThreeBody.Space.Tidal.Shooting.Reduce.Seven'
    A.modules = []
    data = A.raw(src)
    conf = 'def conf : Config := ⟨⟨1,1+3/10^10⟩,7⟩\n\n' + A.bit('ordered','0 < conf.order')
    conf += ''.join(A.literal(face+k, data[face+k]) for face in ('lo','hi')
                    for k in ('Base','Norm','Root','Sq','Res','Force'))
    A.write('Input','ThreeBody.SpaceFlyoutReduceSeal',conf)
    for face, sign in (('lo','-'),('hi','+')):
        A.exterior(face, sign)
    for name in A.modules:
        dest_mod = A.folder/(name+'.lean')
        result = dest_mod.read_text().replace('conf','lowConf').replace('10^10⟩,7⟩','10^10⟩,5⟩')
        dest_mod.write_text(result)
    def preamble(suffix, prepend):
        f = A.folder/(A.prefix+suffix+'.lean')
        head = 'namespace '+A.namespace+'\n\n'
        src = f.read_text()
        assert src.count(head)==1
        f.write_text(src.replace(head, head+prepend))
    A.system()
    preamble('Field','def conf : Config := ⟨lowConf.speed,lowConf.order+2⟩\n\n'+''.join(A.literal(a,data[a]) for a in ('F','G','torque')+A.AXES))
    field = A.folder/(A.prefix+'Field.lean')
    fs = field.read_text().replace('module\n', 'module\n\npublic import ThreeBody.SpaceFlyoutReduceDegree\n')
    fs = fs.replace('theorem gravity_ok', A.tile_fact('step','sqr conf Jet.distance = distanceSq')+
        'theorem degree : 0 < conf.order := by decide +kernel\n\ntheorem gravity_ok')
    fs = fs.replace('  paired conf ', '  paired_extended lowConf ').replace(
        'hiAttempt bundleF', 'hiAttempt step bundleF')
    field.write_text(fs)
    partition(data)
    digest(data)
    (A.folder/'modules.txt').write_text(''.join(m+'\n' for m in A.modules))

if __name__=='__main__':
    if len(sys.argv) != 3: raise SystemExit('usage: kernel7.py table.raw directory')
    generate(*sys.argv[1:])
