module

public import ThreeBody.FlyStay

/-! # A uniform velocity bound independent of the length of the escaping tail -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

variable {z : ℝ → Phase}
namespace Run
variable (H : Run z T)
include H

variable (G : Leaving (z 0))
include G

lemma velocity_pos (ht : t ∈ Icc 0 T) : 0 < ‖speed (z t)‖ := by
  have hx := (H.stay G ht).1
  have hp : 0 < (speed (z t)).im := lt_of_lt_of_le (by norm_num) hx
  exact hp.trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm _))

lemma velocity_rate (ht : t ∈ Icc 0 T) :
    ∃ d, HasDerivAt (fun u => ‖speed (z u)‖) d t ∧ d ≤ length (z t) * (12 / height (z t)^2) := by
  have hv := H.velocity_pos G ht
  have ht' := (H.dv ht).norm_sq.sqrt (sq_pos_of_pos hv).ne'
  simp only [Function.comp_apply,Real.sqrt_sq (norm_nonneg _)] at ht'
  refine ⟨_,ht',?_⟩
  rw [real_inner_smul_right,div_le_iff₀ (by positivity)]
  have hh := real_inner_le_norm (speed (z t)) (gravity (z t))
  have hb := hh.trans (mul_le_mul_of_nonneg_left (forces_far (H.far G ht)).2 hv.le)
  linarith only [mul_le_mul_of_nonneg_left hb (length_nn (z t))]

lemma velocity_budget (ht : t ∈ Icc 0 T) :
    ∃ d, HasDerivAt (fun u => ‖speed (z u)‖ + 60 / height (z u)) d t ∧ d ≤ 0 := by
  obtain ⟨d,hd,hb⟩ := H.velocity_rate G ht
  have hh : 0 < height (z t) := by linarith only [(H.far G ht).1]
  refine ⟨_,hd.add ((hasDerivAt_const t (60:ℝ)).div (H.dheight ht) hh.ne'),?_⟩
  have hu := (H.stay G ht).1
  have hl := length_nn (z t)
  have hg := mul_le_mul_of_nonneg_left hu hl
  field_simp
  field_simp at hb
  linarith only [hb,hg]

lemma velocity_bound (ht : t ∈ Icc 0 T) : ‖speed (z t)‖ ≤ ‖speed (z 0)‖ + 1 := by
  have hi := Escape.decreasing (f := fun u => ‖speed (z u)‖ + 60 / height (z u)) ht.1
    (fun _ hx => H.velocity_budget G (Icc_subset_Icc_right ht.2 hx))
  have ha : 60 / height (z 0) ≤ 60/10000 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) G.above
  have hh : 0 < height (z t) := by linarith only [(H.far G ht).1]
  linarith only [hi,ha,show 0 < 60/height (z t) by positivity]

lemma energy_bound (ht : t ∈ Icc 0 T) :
    |innerEnergy (z t)| ≤ |energy (z 0)| + (‖speed (z 0)‖+1)^2 := by
  have h := H.energy_eq ht
  rw [energy] at h
  rw [abs_of_neg ((H.bound_pair G ht).1.trans (by norm_num))]
  linarith only [h,pow_le_pow_left₀ (norm_nonneg _) (H.velocity_bound G ht) 2,
    inv_nonneg.mpr (norm_nonneg (minus (z t))),inv_nonneg.mpr (norm_nonneg (plus (z t))),
    neg_le_abs (energy (z 0)),sq_nonneg ‖speed (z t)‖]

lemma rate_bound (ht : t ∈ Icc 0 T) : ‖rate (z t)‖ ≤ 1 := by
  have h := (H.defect_eq ht).trans G.lifted
  unfold defect at h
  have hh := mul_nonpos_of_nonpos_of_nonneg ((H.bound_pair G ht).1.le.trans (by norm_num))
    (length_nn (z t))
  nlinarith only [h,hh]

end Run

end ThreeBody.Release.Escape.Lift
