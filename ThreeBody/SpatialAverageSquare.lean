module

public import ThreeBody.SpatialAveragePeriodic

/-! # A collision-safe calculation of the radial mean square -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Average
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats radial profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

open RadialPhase (mean mean_rate anomaly anomaly_mean mean_anomaly profile_cont)

def centered (x : ℝ) := profile x ^ 2 - 5/2

def wave (u : ℝ) := 3/2 * (sin u * cos u - sin u) + sin u ^ 3 / 3

lemma centered_cont : Continuous centered :=
  (profile_cont.pow 2).sub continuous_const

lemma wave_rate (u : ℝ) :
    HasDerivAt wave (centered (mean u) * (1-cos u)) u := by
  have hs := hasDerivAt_sin u
  have hc := hasDerivAt_cos u
  have he := (((hs.mul hc).sub hs).const_mul (3/2)).add ((hs.pow 3).div_const 3)
  convert! he using 1
  rw [centered,profile,anomaly_mean]
  norm_num
  linear_combination (3/2 - cos u) * Real.sin_sq_add_cos_sq u

/-- Reparametrize the integral, so the argument also works at the zero
of the time derivative of the collision-ejection parametrization. -/
theorem cumulative_square (u : ℝ) : primitive centered (mean u) = wave u := by
  let F := fun v => primitive centered (mean v) - wave v
  have hh : ∀ v, HasDerivAt F 0 v := by
    intro v
    have h := (slope centered_cont (mean v)).comp v (mean_rate v)
    simpa only [sub_self] using! h.sub (wave_rate v)
  have hz : F 0 = 0 := by simp [F,primitive,wave,mean]
  exact sub_eq_zero.mp ((zero_rate hh u 0).trans hz)

lemma square_integral (x : ℝ) : primitive centered x = wave (anomaly x) := by
  simpa only [mean_anomaly] using cumulative_square (anomaly x)

lemma square_bound (x : ℝ) : |primitive centered x| ≤ 4 := by
  rw [square_integral,wave]
  have hs := abs_sin_le_one (anomaly x)
  have hc := abs_cos_le_one (anomaly x)
  have hp := mul_le_mul hs hc (abs_nonneg _) zero_le_one
  have hb := pow_le_pow_left₀ (abs_nonneg _) hs 3
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3/2),abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<3)]
  have ht := abs_sub (sin (anomaly x)*cos (anomaly x)) (sin (anomaly x))
  rw [abs_mul] at ht
  linarith only [ht,hp,hs,hb]

end Tidal.Average

end ThreeBody.Space
