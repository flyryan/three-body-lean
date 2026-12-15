module

public import ThreeBody.SpaceFlyoutStepsScale
public import ThreeBody.SpaceFlyoutStepsPush

/-! # Uniform linear lower support for the signed torque -/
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
namespace Tidal.Shooting.Steps
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {n m i : ℕ} {φ : ℝ → ℝ} {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Tilt Tilt.Kick
open Tidal.BoundedPair (clearance)
open Tidal.RadialPhase (lenz pairing)
variable (F : Sweep p k)

/-- The very short interval near an actual or almost collision may have
negative torque. This affine support is valid through that interval. -/
lemma support (hw : 0 < h) (hs : 0 < s) (hc : 49/50*h ≤ c) (hb : s ≤ 5*h)
    (hr : 0 ≤ r) (hl : |d| ≤ 2*r^2/c^3)
    (hu : 1/100 ≤ r → 2/5*r^2/s^3 ≤ d) :
    r-1/4 ≤ 5000*h^3*(r*d) := by
  by_cases hm : r < 1/100
  · have hc' := lt_of_lt_of_le (by positivity : 0 < 49/50*h) hc
    have hx : |d| ≤ 3*r^2/h^3 := by
      refine hl.trans ((div_le_div_of_nonneg_left (by positivity)
        (pow_pos (by positivity : 0 < 49/50*h) 3) (pow_le_pow_left₀ (by positivity) hc 3)).trans ?_)
      field_simp
      nlinarith only [sq_nonneg r]
    have hf := (div_le_iff₀ (pow_pos hw 3)).mp (show -(3*r^2)/h^3 ≤ d by
      rw [neg_div];exact (abs_le.mp hx).1)
    linarith only [mul_le_mul_of_nonneg_left hf hr,hm,pow_le_pow_left₀ hr hm.le 3]
  have ht := hu (le_of_not_gt hm)
  have he : 2/5*r^2/(5*h)^3 ≤ d :=
    (div_le_div_of_nonneg_left (by positivity) (pow_pos hs _) (pow_le_pow_left₀ hs.le hb 3)).trans ht
  have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mp he) hr
  by_cases hq : 1/4 ≤ r
  · linarith only [hh,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hq 2) hr]
  have hd : 0 ≤ d := le_trans (by positivity) ht
  exact le_trans (by linarith only [hq] : r-1/4 ≤ 0) (by positivity)

theorem gain (hs : s ∈ Icc (F.tick n) (F.tick (n+1))) :
    F.radius s-1/4 ≤ 5000*(weight F n)^3*(F.radius s*drive (F.f (F.α s))) := by
  have ht := F.ray.nonneg ((F.tick_nonneg n).trans hs.1)
  exact support (weight_pos F n) (F.trial.scale_pos ht) (control F hs).1 (control F hs).2
    (norm_nonneg _) (torque_size F ht) (drive_floor F ht)

end Tidal.Shooting.Steps

end ThreeBody.Space
