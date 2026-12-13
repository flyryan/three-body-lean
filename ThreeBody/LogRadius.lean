module

public import ThreeBody.TurnError
public import Mathlib.Tactic.Positivity

/-! # From changes in log radius to differences of return times

Write K(t,ℓ) for the scaled energy at time t from the first alignment
and ℓ for its value at that alignment. On a path of constant final
energy k the measured quantity is x = log(ℓ/k). The rate identity is
the differentiated constant-energy condition.
-/
@[expose] public section
noncomputable section
open Set
namespace ThreeBody.Lobe

/-- Only the portion from 0 to ℓ of each energy slice is used. -/
structure LogRadius (x : ℝ → ℝ) (k : ℝ) : Prop where
  cont : ContinuousOn x window
  data : ∀ t ∈ Ioo left right, ∃ (u v : ℝ) (L : ℝ → ℝ),
    0 < u ∧ 244/100 ≤ v ∧ L 0 = 0 ∧ L u = k ∧
    ContinuousOn L (Icc 0 u) ∧ DifferentiableOn ℝ L (Ioo 0 u) ∧
    (∀ z ∈ Ioo 0 u, 42/10 ≤ deriv L z) ∧ 0 < deriv L u ∧ deriv L u ≤ 65/10 ∧
    HasDerivAt x (-(v*k)/(u * deriv L u)) t

namespace LogRadius
variable {x : ℝ → ℝ} {a b k : ℝ} (H : LogRadius x k)
include H

/-- The lower bound 3/2 improves on 3/4 when both bounds for the energy
derivative hold on each vertical segment starting at zero. -/
theorem fast {t : ℝ} (ht : t ∈ Ioo left right) :
    DifferentiableAt ℝ x t ∧ deriv x t ≤ -3/2 := by
  obtain ⟨u,v,L,hu,hv,h₀,hu',hc,hd,low,pos,high,hx⟩ := H.data t ht
  have l : 42/10 * (u-0) ≤ L u - L 0 := by
    apply (convex_Icc (0 : ℝ) u).mul_sub_le_image_sub_of_le_deriv hc _ _
      0 (left_mem_Icc.mpr hu.le) u (right_mem_Icc.mpr hu.le) hu.le
    · rw [interior_Icc]
      exact hd
    rw [interior_Icc]
    exact low
  rw [hu',h₀,sub_zero,sub_zero] at l
  have kp : 0 ≤ k := le_trans (by positivity) l
  refine ⟨hx.differentiableAt, ?_⟩
  rw [hx.deriv,div_le_iff₀ (mul_pos hu pos)]
  linarith only [mul_le_mul_of_nonneg_right hv kp, mul_le_mul_of_nonneg_left high hu.le, l, hu]

theorem clock : Clock x := by
  refine ⟨H.cont, fun t ht => (H.fast ht).1.differentiableWithinAt, ?_⟩
  intro t ht
  linarith only [(H.fast ht).2]

theorem step (ha : a ∈ window) (hb : b ∈ window)
    (h : 0 < x a - x b) (q : x a - x b ≤ 164 / 10^39) :
    0 < b-a ∧ b-a ≤ 110 / 10^39 := by
  have lt := (H.clock.falls.lt_iff_gt hb ha).mp (sub_pos.mp h)
  have d : x b - x a ≤ -3/2 * (b-a) := by
    apply (convex_Icc left right).image_sub_le_mul_sub_of_deriv_le H.cont _ _ a ha b hb lt.le
    · rw [interior_Icc]
      exact H.clock.diff
    rw [interior_Icc]
    exact fun t ht => (H.fast ht).2
  exact ⟨sub_pos.mpr lt,by linarith only [d,q]⟩

end LogRadius
end ThreeBody.Lobe
