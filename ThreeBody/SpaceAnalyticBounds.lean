module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! # A common Picard radius from a bound on the doubled ball -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open Metric
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {G : F → F} {A r : ℝ}

/-- A single bound on the field and its Lipschitz constant, and a disk
radius for which one Picard step gains at least a factor of two. -/
structure DiscBound (G : F → F) (A r : ℝ) : Prop where
  smooth : Differentiable ℂ G
  size : ∀ x, ‖x‖ ≤ 2 → ‖G x‖ ≤ A
  lip : ∀ x y, ‖x‖ ≤ 2 → ‖y‖ ≤ 2 → ‖G x - G y‖ ≤ A * ‖x - y‖
  large : 1 ≤ A
  pos : 0 < r
  step : A * r ≤ 1/2

lemma disc_bound [FiniteDimensional ℂ F] (h : ContDiff ℂ 1 G) :
    ∃ A r : ℝ, DiscBound G A r := by
  let := FiniteDimensional.proper ℂ F
  have hc := isCompact_closedBall (0:F) 2
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn h.continuous.continuousOn
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn
    (h.continuous_fderiv one_ne_zero).continuousOn
  let A := max 1 (max B C)
  have ha : 1 ≤ A := le_max_left _ _
  have hap : 0 < A := zero_lt_one.trans_le ha
  have hd := h.differentiable one_ne_zero
  refine ⟨A, 1/(2*A), hd, ?_, ?_, ha, by positivity, ?_⟩
  · intro x hx
    exact (hB x (by simpa [mem_closedBall] using hx)).trans
      ((le_max_left B C).trans (le_max_right _ _))
  · intro x y hx hy
    have hc' := (convex_closedBall (0:F) (2:ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hd z) hC (x := y) (y := x)
      (by simpa [mem_closedBall] using hy) (by simpa [mem_closedBall] using hx)
    exact hc'.trans (mul_le_mul_of_nonneg_right
      ((le_max_right B C).trans (le_max_right _ _)) (norm_nonneg _))
  · exact le_of_eq (by field_simp)

lemma DiscBound.contraction (h : DiscBound G A r) {b c : ℝ}
    (hb : 0 ≤ b) (hc : c ≤ r) : A * b * c ≤ b * (1/2) := by
  have ha : 0 ≤ A := zero_le_one.trans h.large
  calc
    A * b * c = b * (A * c) := by ring
    _ ≤ b * (1/2) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hc ha).trans h.step) hb

end ThreeBody.Space
