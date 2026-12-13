module

public import ThreeBody.SpatialMassInput

/-! # Potential, energy and width of the time change -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Enclosures
open ThreeBody.Release Arithmetic

namespace System

variable (s : System)

def coeff (a b : Number) := (s.g.times a).times b

def potential (a b : Number) (p : Point) (h : vec p ≠ 0) :=
  (s.coeff a b).quotient (distance p) ((val_distance p).symm ▸ norm_pos_iff.mpr h)

lemma val_potential (a b : Number) (p : Point) (h : vec p ≠ 0) :
    (s.potential a b p h).val = s.g.val*a.val*b.val / ‖vec p‖ := by
  simp only [potential,coeff,Number.val_quotient,Number.val_times,val_distance]

def binding (X : Trio) (h : Ordinary X) :=
  ((s.potential s.a s.b (firstEdge X) h.edges.1).plus
    (s.potential s.b s.c (nextEdge X) h.edges.2.1)).plus
    (s.potential s.c s.a (lastEdge X) h.edges.2.2)

lemma binding_ok (X : Trio) (h : Ordinary X) :
    (s.binding X h).val = s.physical.binding (points X) := by
  simp only [binding,Number.val_plus,val_potential,firstEdge,nextEdge,lastEdge,vec_diff3,
    Masses.binding,physical,points]
  rw [norm_sub_rev (vec X.1) (vec X.2.2),mul_right_comm s.g.val s.c.val s.a.val]

def energy (X V : Trio) (h : Ordinary X) := (s.spread V).half.minus (s.binding X h)

theorem val_energy (X V : Trio) (h : Ordinary X) :
    (s.energy X V h).val = s.physical.energyOf (points X) (points V) := by
  rw [energy,Number.val_minus,Number.val_half,spread_ok,binding_ok,Masses.energyOf]

def weight (e : Number) :=
  let a := (s.a.recip s.ha).plus (s.b.recip s.hb)
  let b := (a.plus (s.c.recip s.hc)).plus (s.coeff s.a s.b)
  let c := (b.plus (s.coeff s.b s.c)).plus (s.coeff s.c s.a)
  (known 1).bigger (c.plus e.mag)

lemma weight_ok (e : Number) : (s.weight e).val = fieldWeight s.physical e.val := by
  simp only [weight,coeff,Number.val_bigger,Number.val_known,Rat.cast_one,
    Number.val_plus,Number.val_recip,Number.val_times,Number.val_mag]
  rfl

def widthArg (e : Number) := (known 20480).times (s.weight e)

lemma widthArg_value (e : Number) :
    (s.widthArg e).val = 20480 * fieldWeight s.physical e.val := by
  simp [widthArg,weight_ok]

lemma widthArg_pos (e : Number) : 0 < (s.widthArg e).val := by
  rw [widthArg_value]
  exact mul_pos (by norm_num) (fieldWeight_pos _ _)

def params (e : Number) : Params Number :=
  ⟨s.a.recip s.ha,s.b.recip s.hb,s.c.recip s.hc,
   s.coeff s.a s.b,s.coeff s.b s.c,s.coeff s.c s.a,
   e,(s.widthArg e).recip (s.widthArg_pos e)⟩

theorem params_ok (e : Number) :
    Represents Rep (mapParams Number.data (s.params e)) s.physical e.val
      (width s.physical e.val) := by
  have cc (a b : Number) : Rep (s.coeff a b).data (s.g.val*a.val*b.val) := by
    simpa only [coeff,Number.val_times] using (s.coeff a b).rep
  refine ⟨s.a.rep.reciprocal _,s.b.rep.reciprocal _,s.c.rep.reciprocal _,
    cc _ _,cc _ _,cc _ _,e.rep,?_⟩
  simpa only [mapParams,params,Number.val_recip,widthArg_value,width] using
    ((s.widthArg e).recip (s.widthArg_pos e)).rep

end System

end ThreeBody.Space.Enclosures
