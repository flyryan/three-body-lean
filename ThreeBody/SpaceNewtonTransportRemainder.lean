module

public import ThreeBody.SpaceNewtonTransportHessian

/-! # An explicit inverse-square Taylor bound, uniform on a protected segment. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Transport

variable {ι : Type} [Fintype ι] {K S m n₀ : ℕ}

open Local Search
variable {L : Law} {M₀ : Masses} {B₀ B₁ : Box} {g : Panel} {μ : E} {H : Square}
  {r δ ε γ eQ eV T : ℚ}
variable {b : Bundle} {ξ : Axis → ℝ} {η : ℚ}

lemma second_order {f f₁ f₂ : ℝ → E} {C : ℝ}
    (h : ∀ a ∈ Icc (0:ℝ) 1, HasDerivAt f (f₁ a) a ∧
      HasDerivAt f₁ (f₂ a) a ∧ ‖f₂ a‖ ≤ C) :
    ‖f 1 - f 0 - f₁ 0‖ ≤ C/2 := by
  let k := fun y => f y - f 0 - y • f₁ 0
  let j := fun y => f₁ y - f₁ 0
  have hd (y) (hy : y ∈ Icc (0:ℝ) 1) : HasDerivAt k (j y) y := by
    have d := ((h y hy).1.sub_const (f 0)).sub
      ((hasDerivAt_id' y).smul_const (f₁ 0))
    rw [one_smul] at d
    exact d
  have hj (y) (hy : y ∈ Icc (0:ℝ) 1) : ‖j y‖ ≤ C*y := by
    have hs := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (h t ht).2.1.hasDerivWithinAt) (fun t ht => (h t ht).2.2)
      (left_mem_Icc.mpr zero_le_one) hy
    rwa [sub_zero,Real.norm_of_nonneg hy.1] at hs
  have hb (y : ℝ) : HasDerivAt (fun t => C/2*t^2) (C*y) y := by
    convert (((hasDerivAt_id' y).pow 2).const_mul (C/2)) using 1
    norm_num
    ring
  have hh := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [k]) hb (fun t ht => hj t (Ico_subset_Icc_self ht)) (right_mem_Icc.mpr zero_le_one)
  simpa only [k,one_smul,one_pow,mul_one] using hh

lemma near_remainder (hd : 0 < d) (hu : d+‖v‖ ≤ ‖u‖) :
    ‖pull (u + v) - pull u - variation u v‖ ≤ 3*‖v‖^2/d^4 := by
  let f := fun x : ℝ => u + x • v
  have h (a) (ha : a ∈ Icc (0:ℝ) 1) : d ≤ ‖f a‖ := by
    have hv := norm_sub_le (f a) (a • v)
    rw [show f a - a • v = u by simp [f],norm_smul,Real.norm_of_nonneg ha.1] at hv
    linarith [mul_le_of_le_one_left (norm_nonneg v) ha.2]
  have hh := second_order (f := fun y => pull (f y)) (f₁ := fun y => variation (f y) v)
    (f₂ := fun y => curvature (f y) v) (C := 6*‖v‖^2/d^4) (by
      intro a ha
      have hf : HasDerivAt f v a := by
        simpa only [one_smul] using ((hasDerivAt_id' a).smul_const v).const_add u
      have hp := hd.trans_le (h _ ha)
      exact ⟨deriv_pull hf hp,deriv_variation hf hp,curvature_bound hd (h _ ha) v⟩)
  simp only [f,one_smul,zero_smul,add_zero] at hh
  exact hh.trans_eq (by ring)

theorem pull_remainder (hd : 0 < d) (hu : d+2*ρ ≤ ‖u‖) (hv : ‖v-u‖ ≤ 2*ρ) :
    ‖pull v - pull u - variation u (v-u)‖ ≤ 12*ρ^2/d^4 := by
  have hh := near_remainder (v := v-u) hd ((add_le_add_right hv d).trans hu)
  rw [add_sub_cancel] at hh
  refine hh.trans ?_
  have hp := pow_le_pow_left₀ (norm_nonneg _) hv 2
  exact div_le_div_of_nonneg_right (by linarith only [hp]) (by positivity)

end Transport

end Newton

end ThreeBody.Space
