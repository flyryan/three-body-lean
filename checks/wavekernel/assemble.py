"""Write explicit proof obligations using the output of WaveExport.
Every numerical equality in the emitted modules must reduce in the Lean kernel.
The exporter and this script are outside the proof's trust boundary.
"""
from fractions import Fraction as F
import pathlib
import sys
def raw(path):
    t = {}
    for line in pathlib.Path(path).read_text().splitlines():
        v = line.split()
        if v[0] == 'end': return t
        if v[0] == 'jet':
            a,b = map(int,v[-2:])
            jet = (F(a,b),[])
            t[v[1]]=jet
        elif v[0] == 'row':
            row = (int(v[1]),[])
            jet[1].append(row)
        else:
            x = list(map(int,v))
            row[1].append((tuple(x[:7]),F(*x[7:])))
    raise ValueError('unexpected end')

def signed(x):
    return str(x) if x>=0 else '('+str(x)+')'
def listing(xs):return '[\n  '+',\n  '.join(xs)+']'
def entry(item):
    d,terms=item
    return 'entry %d '%d+listing(['term '+' '.join(map(signed,(*u,q.numerator,q.denominator))) for u,q in terms])
def literal(name,datum):
    cost, rows = datum
    return f'def l{name} : Jet := tile {signed(cost.numerator)} {cost.denominator} '+listing([entry(r) for r in rows])+'\n\n'

AXES = ('turn','work','left','right','barLeft','barRight','range','pace')
HEAD = """@[expose] public section
open ThreeBody.Space ThreeBody.Space.Tidal.Shooting.Wave
open Sparse Numerical ThreeBody.Space.Tidal.Shooting.Reduce
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

"""
def write(suffix,imports,body):
    name = prefix+suffix
    heads = ''.join('public import '+(i if '.' in i else 'ThreeBody.'+prefix+i)+'\n' for i in imports.split())
    text = 'module\n\n'+heads+'\n'+HEAD+'namespace '+namespace+'\n\n'+body.rstrip()+'\n\nend '+namespace+'\n'
    (folder/(name+'.lean')).write_text(text)
    modules.append(name)

def tile_fact(name,statement):
    return f'theorem {name} : {statement} := by\n  apply exact_tile\n  decide +kernel\n\n'

def bit(name,statement):
    return f'theorem {name} : {statement} := by decide +kernel\n\n'

def base(data, n):
    literal_keys = ['lo'+c for c in ('Base','Norm','Root','Res','Sq','Force')]
    literal_keys += ['hi'+c for c in ('Base','Norm','Root','Res','Sq','Force')]
    literal_keys += ['F','G','torque','poly','compress']+list(AXES)+['u'+a for a in AXES]+['rem']
    inp = f'def conf : Config := ⟨⟨1,1⟩,{n}⟩\n\n' + bit('ordered','0 < conf.order')
    inp += ''.join(literal(k,data[k]) for k in literal_keys)
    write('Input','ThreeBody.SpaceFlyoutReduceSeal',inp)

def exterior(prefix, sign):
    s = prefix
    p = 'l'+prefix
    base, norm, root, res, sq, force = (p+c for c in ('Base','Norm','Root','Res','Sq','Force'))
    facts = tile_fact(s+'BaseEq',f'Jet.rat 1 {sign} ratio conf = {base}')
    facts += tile_fact(s+'NormEq',f'normSix conf {base} = {norm}')
    facts += tile_fact(s+'SquareEq',f'sqr conf (Jet.pure {root}.series) = {sq}')
    facts += tile_fact(s+'RemainderEq',f'mul conf {norm} {sq} - Jet.rat 1 = {res}')
    facts += bit(s+'Valid',f'allowed conf {base} {root}.series {res} = true')
    facts += tile_fact(s+'ForceEq',f'mul conf {base} (Jet.adjusted {root}.series {res}) = {force}')
    facts += f"""theorem {s}Attempt : Jet.attempt conf {base} {root}.series = some {force} :=
  inverse conf {base} {root}.series {norm} {sq} {res} {force}
    {s}NormEq {s}SquareEq {s}RemainderEq {s}Valid {s}ForceEq
"""
    write(s.title(),'Input',facts)

def each(prefix):
    return '\n'.join('  · exact '+prefix+a.title() for a in AXES)
def system():
    facts = 'def outside : Exterior := ⟨lF,lG⟩\n\n'
    for a in ('F','G'):
        facts += tile_fact('bundle'+a,f'(bundle conf lloForce lhiForce).{a} = l{a}')
    facts += """theorem gravity_ok : Outside conf outside :=
  paired conf lloBase lhiBase lloRoot.series lhiRoot.series lloForce lhiForce lF lG
    loBaseEq hiBaseEq loAttempt hiAttempt bundleF bundleG

def rates : Rates := ⟨ltorque,columns """+' '.join('l'+c for c in AXES)+'⟩\n\n'
    facts += tile_fact('forceEq','(init conf outside).force = ltorque')
    for a in AXES:
        facts += tile_fact('component'+a.title(),f'(init conf outside).component .{a} = l{a}')
    facts += """theorem dynamics : Ready conf rates := by
  refine field conf outside _ _ gravity_ok forceEq ?_
  intro i
  cases i
""" + each('component')
    write('Field','Lo Hi',facts)

def products():
    facts = 'def cols : Axis → Jet := columns '+' '.join('lu'+c for c in AXES)+'\n\n'
    for a in AXES:
        facts += tile_fact('product'+a.title(),f'product conf lpoly.series rates .{a} = lu{a}')
    facts += """theorem parts : ∀ i, product conf lpoly.series rates i = cols i := by
  intro i
  cases i
""" + each('product')
    write('Rates','Field',facts)

def close():
    facts = tile_fact('whole','assemble ltorque lpoly.series cols = lrem')
    facts += bit('high','lpoly.series.above 1 = true')
    facts += bit('nonnegative','0 ≤ lrem.error')
    facts += bit('annihilate','cancel lrem = true')
    facts += """theorem polynomial : Checked conf lpoly.series lrem.error :=
  certify dynamics parts whole ordered high nonnegative annihilate

"""
    facts += tile_fact('compact','Jet.pure (condense lpoly.series) = lcompress')
    facts += 'def formula : Numerical.Formula := ⟨lcompress.series,23/10^13⟩\n\n'
    facts += bit('enough','tailCost conf lrem.error ≤ 23/10^13')
    facts += """theorem bound : Priced conf formula :=
  priced polynomial (congrArg Jet.series compact) enough
"""
    write('Seal','Rates',facts)

def launch():
    facts = """open Enclosures
def starting : Numerical.Request := .speed (point 80 1)

theorem narrow : within 80 (-(18036201/10^13)) (-(18036154/10^13))
    (trial formula starting 80 2) = true := by decide +kernel

theorem threshold {k : ℝ} (s : Slow.selects 1 k) :
    -(18036201/10^13) < k ∧ k < -(18036154/10^13) := by
  have hp : conf.speed.Allows 1 := by norm_num [Speed.Allows, conf]
  have hd : starting.Matches 80 1 k := by
    change Holds 80 (point 80 1) 1
    simpa using point_ok 80 1
  have h := enclose bound hp s hd (by decide) narrow
  push_cast at h
  exact h

theorem unique_velocity :
    ∃! k : ℝ, Slow.selects 1 k ∧ -(18036201/10^13) < k ∧ k < -(18036154/10^13) := by
  let g := Slow.Curve.constant (p:=1) le_rfl
  exact ⟨g.tuned,⟨g.aims, threshold g.aims⟩,fun _ h => g.only.mp h.1⟩
"""
    write("Launch","Seal ThreeBody.SpaceFlyoutReduceLaunch",facts)

def rectangles():
    facts = """open Slow Depth Tidal.Shooting.Steps
open _root_.ThreeBody.Space.Tidal.BoundedPair (lengthAt)
open Set
variable {p k t : ℝ} {D : Set ℝ} {f : ℝ → Triple3} {τ : ℕ → ℝ}
  {leftSide : Prop}

theorem range_nearby (hp : 1 ≤ p) (hu : p ≤ 1+3/10^10) :
    -(18036201/10^13) - 3/10^10/480 < (Curve.constant hp).tuned ∧
    (Curve.constant hp).tuned < -(18036154/10^13) + 3/10^10/480 := by
  let g := Curve.constant (p:=1) le_rfl
  obtain ⟨ha,hb⟩ := threshold g.aims
  have hc := speed_control (Curve.constant hp).aims g.aims
  rw [abs_of_nonneg (sub_nonneg.mpr hp),abs_le] at hc
  constructor <;> linarith only [ha,hb,hc.1,hc.2,hu]

theorem left_box (hp : 1 ≤ p) (hu : p ≤ 1+3/10^10)
    (hl : -(1804084/10^12) ≤ k) (hk : k ≤ -(1804083/10^12)) :
    Certified (Curve.constant hp) (1/2^32) k True := by
  obtain ⟨ha,hb⟩ := range_nearby hp hu
  apply first
  refine ⟨by norm_num,by norm_num,?_⟩
  rw [abs_le]
  constructor <;> linarith only [ha,hb,hl,hk]

theorem right_box (hp : 1 ≤ p) (hu : p ≤ 1+3/10^10)
    (hl : -(18031526/10^13) ≤ k) (hk : k ≤ -(18031516/10^13)) :
    Certified (Curve.constant hp) (1/2^32) k False := by
  obtain ⟨ha,hb⟩ := range_nearby hp hu
  apply second
  refine ⟨by norm_num,by norm_num,?_⟩
  rw [abs_le]
  constructor <;> linarith only [ha,hb,hl,hk]

theorem later_minima {hp : 1 ≤ p} (h : History (Curve.constant hp) (1/2^32) k leftSide D f τ)
    (ht : 68919444 < t) (hs : IsLocalMin (lengthAt f) t) :
    24/25 / 2^64 < lengthAt f t ∧ lengthAt f t < 26/25 / 2^64 := by
  have hj := h.after (n:=11486574) (by norm_num) (by norm_num) (by norm_num;exact ht) hs
  norm_num at hj ⊢
  exact hj

theorem any_closest {hp : 1 ≤ p} (h : History (Curve.constant hp) (1/2^32) k leftSide D f τ)
    (ht : Hit f t) : t ≤ 3071118 := by
  have hi := h.time_bound 511852 (by norm_num) t ht
  norm_num at hi
  exact hi
"""
    write('Boxes','Launch ThreeBody.SpaceFlyoutReduceHistory',facts)

def generate():
    data = raw(sys.argv[1])
    base(data, 5)
    exterior("lo", "-")
    exterior("hi", "+")
    system()
    products()
    close()
    launch()
    rectangles()
    (folder/'modules.txt').write_text(''.join(m+'\n' for m in modules))

if __name__ == '__main__':
    if len(sys.argv) != 3:
        raise SystemExit('usage: assemble.py order5.raw build-directory')
    folder = pathlib.Path(sys.argv[2])
    folder.mkdir(exist_ok=True, parents=True)
    modules = []
    prefix = 'WaveFive'
    namespace = 'ThreeBody.Space.Tidal.Shooting.Reduce.Five'
    generate()
