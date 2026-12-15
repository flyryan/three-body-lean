module

public import ThreeBody.SpatialWeightTest

/-! # A quarter of the late successes remain after doubling a late deadline -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Weight
open Variation Spacing Tube Wait MeasureTheory
variable {k l b T s t δ ρ c a z h R ε C : ℝ} {φ w : ℝ → ℝ} {H : Curve φ} {E U : Set ℝ}
variable {μ : Measure ℝ} [IsFiniteMeasure μ]
variable {P L : ℝ}

lemma tail_fraction (hz : 1 ≤ z) : 1-distribution z = 1/(3*z^2) := by
  rcases hz.eq_or_lt with rfl | hz
  · norm_num [distribution]
  unfold distribution
  rw [ite_eq_right (not_le.mpr hz),sub_sub_cancel]

lemma dilation (hz : 1 ≤ z) (hd : 1 ≤ δ) :
    (1-distribution (δ*z))/(1-distribution z) = 1/δ^2 := by
  have hp : 0 < z := zero_lt_one.trans_le hz
  have hq : 0 < δ := zero_lt_one.trans_le hd
  rw [tail_fraction (one_le_mul_of_one_le_of_one_le hd hz),tail_fraction hz]
  field_simp

omit [IsFiniteMeasure μ] in
/-- Only the local density at the accumulation velocity enters here.
In particular, earlier collision settings may carry atoms. -/
theorem late_ratio (hr : Record H P L) (g : Laws H c) (ht : Flat μ H.tuned a)
    (ha : 0 < a) (hz : 1 ≤ z) (hd : 1 ≤ δ) :
    Tendsto (fun R => μ.real (pending φ (byTime φ P L (δ*z)) R) /
      μ.real (pending φ (byTime φ P L z) R)) (𝓝[>] 0) (𝓝 (1/δ^2)) := by
  have hp := zero_lt_one.trans_le hz
  have hq := zero_lt_one.trans_le hd
  rw [←dilation hz hd]
  exact (at_time hr (mul_pos hq hp)).ratio (at_time hr hp) g ht ha

omit [IsFiniteMeasure μ] in
theorem quarter (hr : Record H P L) (g : Laws H c) (ht : Flat μ H.tuned a)
    (ha : 0 < a) (hz : 1 ≤ z) :
    Tendsto (fun R => μ.real (pending φ (byTime φ P L (2*z)) R) /
      μ.real (pending φ (byTime φ P L z) R)) (𝓝[>] 0) (𝓝 (1/4)) := by
  convert late_ratio hr g ht ha hz (show (1:ℝ) ≤ 2 by norm_num) using 2
  norm_num

end Tidal.Shooting.Slow.Weight

end ThreeBody.Space
