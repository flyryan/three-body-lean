module

public import ThreeBody.FlyBlock

/-! # Bounding the entire remaining change in the velocity of the third body -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

variable {z w : ℝ → Phase} {p q : Phase} {L R A B C δ : ℝ}

namespace Run
variable (H : Run z T) (G : Leaving (z 0))
include H G

lemma component_budget (ht : t ∈ Icc 0 T) (v : ℂ) :
    ∃ b, HasDerivAt (fun r => ⟪v, speed (z r)⟫ - ‖v‖ * 60 / height (z r)) b t ∧ 0 ≤ b := by
  have hh := H.far G ht
  have hy : 0 < height (z t) := lt_of_lt_of_le (by norm_num) hh.1
  have hv := (hasDerivAt_const t v).inner ℝ (H.dv ht)
  simp only [inner_zero_left,add_zero,real_inner_smul_right] at hv
  refine ⟨_,hv.sub ((hasDerivAt_const t (‖v‖*60)).div (H.dheight ht) hy.ne'),?_⟩
  have hf := (neg_le_abs ⟪v,gravity (z t)⟫).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (forces_far hh).2 (norm_nonneg v)))
  rw [← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hy)] at hf
  have hp : 0 ≤ ⟪v,gravity (z t)⟫ * height (z t)^2 + ‖v‖ * 60 * drift (z t) := by
    linarith only [hf,mul_le_mul_of_nonneg_left (H.stay G ht).1 (norm_nonneg v)]
  field_simp
  linarith only [mul_nonneg (length_nn (z t)) hp]

lemma speed_difference (hs : 0 ≤ S) (ht : S ≤ T) :
    dist (speed (z T)) (speed (z S)) ≤ 60 / height (z S) := by
  let v := speed (z S) - speed (z T)
  have hm : ⟪v,speed (z S)⟫ - ‖v‖*60/height (z S) ≤
      ⟪v,speed (z T)⟫ - ‖v‖*60/height (z T) :=
    Escape.increasing (f := fun s => ⟪v,speed (z s)⟫ - ‖v‖ * 60 / height (z s)) ht
      (fun _ h => H.component_budget G ⟨hs.trans h.1,h.2⟩ v)
  have hy : 0 < height (z T) :=
    lt_of_lt_of_le (by norm_num) (H.far G (right_mem_Icc.mpr (hs.trans ht))).1
  have hx : 0 < height (z S) := lt_of_lt_of_le (by norm_num) (H.far G ⟨hs,ht⟩).1
  have hv : ‖v‖^2 = ⟪v,speed (z S)⟫ - ⟪v,speed (z T)⟫ := by
    rw [← inner_sub_right];exact (real_inner_self_eq_norm_sq v).symm
  rw [dist_comm,dist_eq_norm_sub]
  change ‖v‖ ≤ _
  rcases (norm_nonneg v).eq_or_lt with he|he
  · rw [← he];positivity
  apply le_of_mul_le_mul_left _ he
  rw [← mul_div_assoc]
  linarith only [hm,hv,show 0 ≤ ‖v‖*60/height (z T) by positivity]

end Run

end ThreeBody.Release.Escape.Lift
