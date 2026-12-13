module

public import ThreeBody.SpatialSamples

/-! # Masses, center of mass and kinetic energy from the input -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Enclosures
open ThreeBody.Release Arithmetic

structure System where
  a : Number
  b : Number
  c : Number
  g : Number
  ha : 0 < a.val
  hb : 0 < b.val
  hc : 0 < c.val
  hg : 0 < g.val

namespace System

variable (s : System)

noncomputable def physical : Masses :=
  ⟨s.a.val,s.b.val,s.c.val,s.g.val,s.ha,s.hb,s.hc,s.hg⟩

def total := (s.a.plus s.b).plus s.c

@[simp] lemma val_total : s.total.val = s.physical.total := by
  simp only [total,Number.val_plus,physical,Masses.total]

lemma total_pos : 0 < s.total.val := s.val_total.symm ▸ s.physical.total_pos

def mass2 := s.b.quotient s.total s.total_pos
def mass3 := s.c.quotient s.total s.total_pos

lemma mass2_ok : Rep s.mass2.data (s.physical.m₂ / s.physical.total) := by
  simpa only [mass2,Number.val_quotient,val_total,physical] using s.mass2.rep

lemma mass3_ok : Rep s.mass3.data (s.physical.m₃ / s.physical.total) := by
  simpa only [mass3,Number.val_quotient,val_total,physical] using s.mass3.rep

def center (X : Trio) :=
  scaled (s.total.recip s.total_pos)
    (sum3 (sum3 (scaled s.a X.1) (scaled s.b X.2.1)) (scaled s.c X.2.2))

@[simp] lemma center_ok (X : Trio) : vec (s.center X) = s.physical.center (points X) := by
  simp only [center,vec_scaled,Number.val_recip,val_total,vec_sum3]
  rfl

def drift (X V : Trio) (t : Number) := sum3 (s.center X) (scaled t (s.center V))

@[simp] lemma drift_ok (X V : Trio) (t : Number) :
    vec (s.drift X V t) = s.physical.center (points X) + t.val • s.physical.center (points V) := by
  simp only [drift,vec_sum3,vec_scaled,center_ok]

def weighted (a b : Number) (u : Point) :=
  ((a.times b).quotient s.total s.total_pos).times (numbers.dot3 u u)

def spread (V : Trio) :=
  ((s.weighted s.a s.b (firstEdge V)).plus (s.weighted s.b s.c (nextEdge V))).plus
    (s.weighted s.a s.c (diff3 V.2.2 V.1))

lemma spread_ok (V : Trio) : (s.spread V).val = s.physical.spread (points V) := by
  simp only [spread,weighted,Number.val_plus,Number.val_times,Number.val_quotient,val_total,
    val_dot3,firstEdge,nextEdge,vec_diff3]
  rfl

end System

end ThreeBody.Space.Enclosures
