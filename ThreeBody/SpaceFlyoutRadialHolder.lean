module

public import ThreeBody.SpaceFlyoutRadialTrigonometry

/-! # Global two-thirds Hölder control of the radial Kepler profile -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace RadialPhase
open BoundedPair (Tail Outcome lengthAt clearance)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
lemma cosine_order (hab : a ≤ b) :
    |cos b - cos a|^3 ≤ 28 * (mean b - mean a)^2 := by
  have hu := sub_nonneg.mpr (mean_strict.monotone hab)
  by_cases h : b-a ≤ 4
  · have hd := cubic_mean hab h
    have hc := pow_le_pow_left₀ (sq_nonneg _) (cosine_square a b) 3
    have hm := mul_le_mul_of_nonneg_right hd (pow_nonneg hu 3)
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 2 ≠ (0:ℕ) by decide)).mp
    rw [←pow_mul,Nat.mul_comm,pow_mul,sq_abs]
    linarith only [hc,hm,pow_nonneg hu 4]
  have hm : 2 ≤ mean b - mean a := by
    unfold mean
    linarith only [h,sin_le_one b,neg_one_le_sin a]
  have hi : |cos b - cos a| ≤ 2 := abs_le.mpr
    ⟨by linarith only [neg_one_le_cos b,cos_le_one a],
     by linarith only [cos_le_one b,neg_one_le_cos a]⟩
  linarith only [pow_le_pow_left₀ (abs_nonneg _) hi 3,pow_le_pow_left₀ two_pos.le hm 2]

lemma cosine_holder (a b : ℝ) :
    |cos b - cos a|^3 ≤ 28 * (mean b - mean a)^2 := by
  rcases le_total a b with h|h
  · exact cosine_order h
  rw [abs_sub_comm,sub_sq_comm]
  exact cosine_order h

/-- Uniformly in the two times, including meetings with the origin. -/
theorem profile_holder (x y : ℝ) :
    |profile x - profile y|^3 ≤ 28*(x-y)^2 := by
  have h := cosine_holder (anomaly y) (anomaly x)
  rw [mean_anomaly,mean_anomaly] at h
  rwa [profile,profile,sub_sub_sub_cancel_left,abs_sub_comm]

lemma upper_abs_cube {x y : ℝ} (a b : ℝ) (ha : |a|^3 ≤ x) (hb : |b|^3 ≤ y) :
    |a+b|^3 ≤ 4*(x+y) := by
  have ht := pow_le_pow_left₀ (abs_nonneg _) (abs_add_le a b) 3
  have hh := mul_nonneg (sq_nonneg (|a|-|b|)) (add_nonneg (abs_nonneg a) (abs_nonneg b))
  linarith only [ha,hb,ht,hh]

end RadialPhase
end Tidal

end ThreeBody.Space
