module

public import ThreeBody.FlyVirial
public import ThreeBody.EscapeClock

/-! # The integrated separation and the third body’s height both grow at least linearly -/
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

theorem clock_gain (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : ∀ r ∈ Icc 0 T, ∃ b, HasDerivAt g b r ∧ length (z r) ≤ b) :
    T ≤ 20 + clockCost (z 0) * (g T - g 0) := by
  have hm : (radial (z 0) + clockCost (z 0)*g 0 - 0) ≤
      radial (z T) + clockCost (z 0)*g T - T := by
    apply Escape.increasing (f := fun r => radial (z r) + clockCost (z 0)*g r - r) hT
    intro r hr
    obtain ⟨b,hb,hle⟩ := hg r hr
    refine ⟨_,((H.radial_deriv G hr).add (hb.const_mul _)).sub (hasDerivAt_id' r),?_⟩
    linarith only [mul_le_mul_of_nonneg_left (H.offset_bound G hr) (length_nn (z r)),
      mul_le_mul_of_nonneg_left hle (cost_pos (z 0)).le]
  linarith only [hm,(abs_le.mp (H.radial_bound G (left_mem_Icc.mpr hT))).1,
    (abs_le.mp (H.radial_bound G (right_mem_Icc.mpr hT))).2]

theorem height_gain (hT : 0 ≤ T) :
    T ≤ 20 + 5 * clockCost (z 0) * (height (z T) - height (z 0)) := by
  have h := H.clock_gain G hT (g := fun r => 5 * height (z r)) (by
    intro r hr
    refine ⟨_,(H.dheight hr).const_mul 5,?_⟩
    linarith only [mul_le_mul_of_nonneg_left (H.stay G hr).1 (length_nn (z r))])
  linarith only [h]

theorem integral_gain (hT : 0 ≤ T) (hS : 0 ≤ S) {f : ℝ → ℝ} (hf : Continuous f)
    (hp : ∀ t ≥ 0, 0 ≤ f t) (he : ∀ t ≥ 0, f (S+t) = length (z t)) :
    T ≤ 20 + clockCost (z 0) * ∫ r in (0:ℝ)..(S+T), f r := by
  let τ := fun t => ∫ r in (0:ℝ)..t, f r
  have hd (t : ℝ) : HasDerivAt τ (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have h := H.clock_gain G hT (g := fun r => τ (S+r)) (by
    intro r hr
    refine ⟨_,(hd _).comp r ((hasDerivAt_id' r).const_add S),?_⟩
    simp only [mul_one,he _ hr.1,le_refl])
  rw [add_zero] at h
  have hn : 0 ≤ τ S := intervalIntegral.integral_nonneg hS fun _ hi => hp _ hi.1
  change T ≤ 20 + clockCost _ * τ _
  linarith only [h,mul_nonneg (cost_pos (z 0)).le hn]

end Run

end ThreeBody.Release.Escape.Lift
