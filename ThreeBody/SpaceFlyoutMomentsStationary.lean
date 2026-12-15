module

public import ThreeBody.SpaceFlyoutMomentsIntegral

/-! # A dimensionless two-sided bound at every stationary radius -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed separation)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
open Tidal.Shooting.Slow Tidal.Shooting.Depth
namespace Tidal.Shooting.Moments
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {n m i : ℕ} {φ : ℝ → ℝ} {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Tilt Tilt.Kick
open Tidal.BoundedPair (clearance)
open Tidal.Detection (rho)
open Tidal.RadialPhase (lenz pairing)
variable (F : Sweep p k)
variable {γ : ℝ}

/-- The comparison includes the leading inverse-square work correction. -/
def lead (p R : ℝ) := 9/20*(1+(3/500-2/R)/p^2)

lemma lead_eq (hp : 0 < p) (hr : 0 < R) :
    p*R^2*main p R = lead p R := by
  rw [lead,main]
  field_simp
  ring

lemma stationary_algebra {j z J : ℝ} (hp : 0 < p) (hr : 0 < R)
    (hg : p ≤ γ*R) (hz : |z| ≤ 1)
    (hb : |J-(j+main p R+3/25*(0/R^3+3*p*z/R^4))| ≤
      budget γ/((99/50*p)*R^2)) :
    |p*R^2*(J-j)-lead p R| ≤ 127/1000000 + 117/100*γ^2 := by
  have he := mul_le_mul_of_nonneg_left hb (show 0 ≤ p*R^2 by positivity)
  have hl := lead_eq hp hr
  rw [←abs_of_pos (by positivity : 0 < p*R^2),←abs_mul,
    abs_of_pos (by positivity : 0 < p*R^2),
    show p*R^2*(budget γ / (99/50*p*R^2)) = 50/99*budget γ by field_simp,
    show p*R^2*(J-(j+main p R+3/25*(0/R^3+3*p*z/R^4))) =
      p*R^2*(J-j)-lead p R - 9/25*(p^2/R^2)*z by rw [←hl];field_simp;ring] at he
  have hh : p^2/R^2 ≤ γ^2 := by
    rw [div_le_iff₀ (by positivity)]
    simpa only [mul_pow] using pow_le_pow_left₀ hp.le hg 2
  have hz' : |9/25*(p^2/R^2)*z| ≤ 9/25*γ^2 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 9/25*(p^2/R^2))]
    exact (mul_le_of_le_one_right (by positivity) hz).trans
      (mul_le_mul_of_nonneg_left hh (by norm_num))
  rw [←sub_add_cancel (p*R^2*(J-j)-lead p R) (9/25*(p^2/R^2)*z)]
  apply (abs_add_le _ _).trans
  unfold budget at he
  linarith only [he,hz',sq_nonneg γ]

theorem stationary (hk : |k| ≤ 1/100000) (hs : 0 ≤ s) (hd : F.radial s = 0)
    (hg : 0 < γ) (hb : p ≤ γ*track F s) :
    |p*track F s^2*(target p k-F.spin s)-lead p (track F s)| ≤
      127/1000000 + 117/100*γ^2 := by
  have hw := remainder F hk hs hg hb
  have hz : A F.f (F.α s) = 0 := by
    change Kick.weight _ _ * F.radial s = 0
    rw [hd,mul_zero]
  rw [compound,Kick.balance,hz] at hw
  exact stationary_algebra (zero_lt_one.trans_le F.trial.fast)
    (track_pos F hs) hb (data F hk hs).second_bound hw

end Tidal.Shooting.Moments

end ThreeBody.Space
