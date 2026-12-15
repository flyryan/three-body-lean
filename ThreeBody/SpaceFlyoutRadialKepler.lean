module

public import ThreeBody.SpaceFlyoutRadialRotation

/-! # The radial Kepler orbit with a continuous inverse time map -/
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
/-- Kepler's time map at eccentricity one, used with an unwrapped angle. -/
def mean (a : ℝ) := a - sin a

lemma mean_rate (a : ℝ) : HasDerivAt mean (1 - cos a) a :=
  (hasDerivAt_id' a).sub (Real.hasDerivAt_sin a)

lemma mean_cont : Continuous mean := continuous_id.sub continuous_sin

lemma mean_strict : StrictMono mean := by
  intro a b hab
  unfold mean
  by_cases h : b-a ≤ 4
  · have hg : 0 < (b-a)/2 := by linarith only [hab]
    have hs := Real.sin_pos_of_pos_of_lt_pi hg (by linarith only [h,pi_gt_three])
    have hp := mul_le_mul_of_nonneg_left (cos_le_one ((b+a)/2)) (mul_pos two_pos hs).le
    rw [←sin_sub_sin] at hp
    linarith only [hp,sin_lt hg]
  linarith only [h,neg_one_le_sin a,sin_le_one b]

lemma mean_surj : Function.Surjective mean := by
  intro x
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc (f:=mean)
    (show x-1 ≤ x+1 by linarith) mean_cont.continuousOn (show x ∈ Icc _ _ from
      ⟨by unfold mean; linarith only [neg_one_le_sin (x-1)],
       by unfold mean; linarith only [sin_le_one (x+1)]⟩)
  exact ⟨t,ht⟩

def anomaly : ℝ ≃o ℝ := (StrictMono.orderIsoOfSurjective mean mean_strict mean_surj).symm

lemma anomaly_mean (x : ℝ) : anomaly (mean x) = x := anomaly.apply_symm_apply _

lemma mean_anomaly (x : ℝ) : mean (anomaly x) = x := anomaly.symm_apply_apply _

lemma anomaly_shift (x : ℝ) (k : ℤ) :
    anomaly (x + (k:ℝ)*(2*π)) = anomaly x + (k:ℝ)*(2*π) := by
  apply mean_strict.injective
  rw [mean_anomaly,mean,sin_add_int_mul_two_pi]
  have h := mean_anomaly x
  unfold mean at h
  linarith only [h]

lemma anomaly_zero : anomaly 0 = 0 := by simpa only [mean,sin_zero,sub_zero] using anomaly_mean 0

/-- A unit semimajor axis and mean motion one. -/
def profile (x : ℝ) := 1 - cos (anomaly x)

lemma profile_cont : Continuous profile := continuous_const.sub (Real.continuous_cos.comp anomaly.continuous)

lemma profile_periodic : Function.Periodic profile (2*π) := by
  intro x
  have h := anomaly_shift x 1
  rw [Int.cast_one,one_mul] at h
  rw [profile,profile,h,cos_add_two_pi]

lemma profile_nonnegative (x : ℝ) : 0 ≤ profile x := sub_nonneg.mpr (cos_le_one _)

lemma profile_upper (x : ℝ) : profile x ≤ 2 := by
  unfold profile
  linarith only [neg_one_le_cos (anomaly x)]

lemma profile_zero (x : ℝ) : profile x = 0 ↔ ∃ k : ℤ, (k:ℝ)*(2*π) = x := by
  constructor
  · intro hx
    obtain ⟨k,hk⟩ := (cos_eq_one_iff _).mp (sub_eq_zero.mp hx).symm
    refine ⟨k,?_⟩
    have hv := mean_anomaly x
    have hs := Real.sin_add_int_mul_two_pi 0 k
    rw [zero_add,sin_zero] at hs
    rw [←hk,mean,hs,sub_zero] at hv
    exact hv
  rintro ⟨k,rfl⟩
  have h := anomaly_shift 0 k
  rw [anomaly_zero,zero_add] at h
  have hc := Real.cos_add_int_mul_two_pi 0 k
  rw [zero_add,cos_zero] at hc
  rw [profile,h,hc,sub_self]

end RadialPhase
end Tidal

end ThreeBody.Space
