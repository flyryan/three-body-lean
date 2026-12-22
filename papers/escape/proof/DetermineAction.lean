import ClassicalRates

/-! A derivation on this coordinate algebra is determined by the base
coefficients and the twelve edge coordinates. -/
namespace Three.RealPhase
noncomputable section
open MvPolynomial
variable {T : Type} [CommRing T] {φ : Phase →+* T} {D : Phase → T}

lemma sides_zero (d : Rule φ D) {q : Idx → Phase}
    (h : ∀ i, D (q i)=0) (e i) : D (sides q e i)=0 := by
  cases e
  · exact h _
  · exact h _
  · change D (q (Sum.inl i)+q (Sum.inr i))=0
    rw [d.add,h,h,zero_add]

lemma var_zero (d : Rule φ D) (h : ∀ i, D (position i)=0) (e) : D (rootVar e)=0 := by
  have q (i) : D (edgeP e i)=0 := by rw [←position_edge];exact sides_zero d h _ _
  have sq : D (rootVar e * rootVar e)=0 := by
    rw [root_square]
    simp only [dot3,d.add,d.mul,q,zero_mul,mul_zero,add_zero]
  have u : IsUnit (2:T) := by
    have k := ((show IsUnit (2:ℝ) from isUnit_iff_ne_zero.mpr (by norm_num)).map sc).map φ
    rwa [map_ofNat,map_ofNat] at k
  rw [d.mul,mul_comm (D _),←two_mul,←mul_assoc] at sq
  exact (u.mul ((root_unit e).map φ)).mul_left_cancel (by rw [mul_zero];exact sq)

lemma inv_zero (d : Rule φ D) {e} (k : D (rootVar e)=0) : D (invVar e)=0 := by
  have m := congrArg D (inverses e)
  rw [d.mul,k,d.one,zero_mul,zero_add] at m
  exact ((root_unit e).map φ).mul_left_cancel (by rw [mul_zero];exact m)

lemma determined (d : Rule φ D) (c : ∀ r, D (sc r)=0)
    (q : ∀ i, D (position i)=0) (v : ∀ i, D (velocity i)=0) : ∀ p, D p=0 :=
  whole (B:=d.ker) c q v (var_zero d q) (fun e => inv_zero d (var_zero d q e))

namespace Data
variable (m : Data)
lemma dsc (r) : m.derivative (sc r)=0 := m.Dconst _
lemma dvec (a : V ℝ) : m.derivative ∘ (sc ∘ a)=0 := funext fun _ => m.dsc _
lemma dpos (e) : m.derivative ∘ edgeP e=edgeV e := by
  rw [←position_edge,dif_sides m.law,show m.derivative ∘ position=velocity from funext m.Dq,
    speed_edge]

def forcePart (u : Edge → ℝ) (e : Edge) :=
  (sc (u e)*C (m.weight e)) • edgeP e
def total (u : Edge → ℝ) := -(m.forcePart u .x+m.forcePart u .y+m.forcePart u .z)
lemma force_left : m.derivative ∘ edgeV .x=m.total m.cl := by
  funext j
  change m.derivative (X (Sum.inl j))=_
  rw [m.Dv,forceCoord,map_neg,map_add,map_add]
  have eq (e) : C (m.forceTerm e (Sum.inl j))=m.forcePart m.cl e j := by
    change (C (line (m.cl e)*m.weight e*edgeQ e j):Phase)=_
    rw [map_mul,map_mul];rfl
  rw [eq,eq,eq];rfl
lemma force_right : m.derivative ∘ edgeV .y=m.total m.cr := by
  funext j
  change m.derivative (X (Sum.inr j))=_
  rw [m.Dv,forceCoord,map_neg,map_add,map_add]
  have eq (e) : C (m.forceTerm e (Sum.inr j))=m.forcePart m.cr e j := by
    change (C (line (m.cr e)*m.weight e*edgeQ e j):Phase)=_
    rw [map_mul,map_mul];rfl
  rw [eq,eq,eq];rfl

end Data
end
end Three.RealPhase
