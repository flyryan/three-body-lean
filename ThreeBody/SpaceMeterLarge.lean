module

public import ThreeBody.SpaceMeterIndex

/-! # Two large edges at the beginning of every short interval -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Meter
variable {M : Masses} {e b s t x y a P L : ℝ} {z : ℝ → Phase} {p : Phase} {v w : Sphere}

lemma far_edges (H : Valid M e p) (hs : b ≤ barrier (pack p t)) :
    ∃ i : Fin 3, b/4 ≤ edge (i+1) (pack p t) ∧ b/4 ≤ edge (i+2) (pack p t) := by
  let q := (pack p t).1
  have h0 : b ≤ R q := hs.trans
    (mul_le_of_le_one_left (R_nonneg q) (height_le p t))
  have hc : closure q = 0 := by
    change closure (height p t • p) = 0
    have hz := H.closed
    unfold closure Q at hz ⊢
    simp only [Prod.smul_fst,Prod.smul_snd,L_smul,L_smul_right,← smul_add,hz,smul_zero]
  have h₁ : r₁ q ≤ r₂ q + r₃ q := by
    unfold closure at hc
    exact triangle_bound (by rw [← hc]; abel)
  have h₂ : r₂ q ≤ r₃ q + r₁ q := by
    unfold closure at hc
    exact triangle_bound (by rw [← hc]; abel)
  have h₃ : r₃ q ≤ r₁ q + r₂ q := triangle_bound hc
  unfold R at h0
  by_cases ha : r₁ q < b/4
  · refine ⟨0,show b/4 ≤ r₂ q from ?_,show b/4 ≤ r₃ q from ?_⟩ <;> linarith
  by_cases hb : r₂ q < b/4
  · refine ⟨1,show b/4 ≤ r₃ q from ?_,le_of_not_gt ha⟩
    linarith
  exact ⟨2,le_of_not_gt ha,le_of_not_gt hb⟩

lemma strength_le (M : Masses) (hb : 0 < b) (hs : b ≤ barrier v) (hh : b ≤ v.2.2)
    {i : Fin 3} (hj : b/4 ≤ edge (i+1) v) (hk : b/4 ≤ edge (i+2) v) :
    strength M b ≤ 2*barrier v*v.2.2^2*coeff M i*edge (i+1) v*edge (i+2) v := by
  let c := min (c₁ M) (min (c₂ M) (c₃ M))
  have hc : 0 < c :=
    lt_min (strength₁_pos M) (lt_min (strength₂_pos M) (strength₃_pos M))
  have hc' : c ≤ coeff M i := coeff_le M i
  have h0 := hb.trans_le hs
  have h1 := hb.trans_le hh
  have h2 := hc.trans_le hc'
  have h3 := (show 0 < b/4 by positivity).trans_le hj
  rw [show strength M b = 2*b*b^2*c*(b/4)*(b/4) by unfold strength c; ring]
  gcongr

end Meter

end ThreeBody.Space
