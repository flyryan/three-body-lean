module

public import ThreeBody.SpaceFlyoutReduceSort

/-! # Structural cancellation of a finite harmonic series -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open Tidal Tidal.Shooting Tidal.Shooting.Wave Wave.Sparse Wave.Numerical
namespace Tidal.Shooting.Reduce
def collect (r : Row) : Row := ⟨(sort Row.before r.data).foldl Row.insert []⟩

lemma collect_eq : collect = Row.collect := by
  funext r
  simp only [collect,sort_eq,Row.collect]

def discard (a : Band) : Option Band :=
  let v : Band := ⟨a.order,collect a.row⟩
  if v.row.data.isEmpty then none else some v

lemma discard_eq : discard = Series.discard := by
  funext a
  unfold discard
  rw [collect_eq]
  rfl

def trim (P : Series) : Series :=
  let ts := sort (fun a c => a.order ≤ c.order) P.data
  ⟨(ts.foldl Series.merge []).filterMap discard⟩

lemma trim_eq : trim = Series.trim := by
  funext P
  simp only [trim,sort_eq,discard_eq,Series.trim]

def cut (a : Jet) : Jet := ⟨trim a.series,a.error⟩

lemma cut_eq : cut = Jet.cut := by
  funext a
  simp only [cut,trim_eq,Jet.cut]

def cancel (a : Jet) := (trim a.series).data.isEmpty

lemma cancel_eq : cancel = Jet.cancel := by
  funext a
  simp only [cancel,trim_eq,Jet.cancel]

def mul (C : Config) (a d : Jet) : Jet :=
  let f := a.series.data.map (Jet.tag C)
  let g := d.series.data.map (Jet.tag C)
  let cost := a.error * (Jet.tally g + d.error) + Jet.tally f * d.error
  cut ((Jet.cross C f g).widen cost)

lemma mul_eq : mul = Jet.mul := by
  funext C a d
  simp only [mul,cut_eq,Jet.mul]

def sqr (C : Config) (a : Jet) := mul C a a

lemma sqr_eq : sqr = Jet.sqr := by
  funext C a
  simp only [sqr,mul_eq,Jet.sqr]

def realPart (d : Jet) := cut (Jet.scale (1/2) (d + d.bar))

lemma realPart_eq : realPart = Jet.realPart := by
  funext d
  simp only [realPart,cut_eq,Jet.realPart]

def imagPart (C : Config) (d : Jet) := cut (Jet.scale (1/2) (mul C Jet.i (d.bar - d)))

lemma imagPart_eq : imagPart = Jet.imagPart := by
  funext C d
  simp only [imagPart,cut_eq,mul_eq,Jet.imagPart]

end Tidal.Shooting.Reduce

end ThreeBody.Space
