module

public import ThreeBody.SpaceFlyoutPreciseOscillation

/-! # Uniform calibration of the outward velocity -/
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
namespace Tidal.Shooting.Precise
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {n m i : ℕ} {φ : ℝ → ℝ} {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Tilt Tilt.Kick
open Tidal.BoundedPair (clearance)
open Tidal.Detection (rho)
open Tidal.RadialPhase (lenz pairing)
variable (F : Sweep p k)

open Tidal.Shooting.Moments
open Tidal.RadialPhase (reaction vector)
open Flyout (innerMass)
open Tidal.RadialPhase (outside)
lemma outer_control (hk : |k| ≤ 1/100000) (hs : 0 ≤ s) :
    |radialSpeed mass F.f (F.α s)^2 - p^2 + 6*(1/500 - 1/rho mass F.f (F.α s))| ≤ 123/10^9 := by
  have h : |F.heat s-F.heat 0| ≤ 16/10^10 := by
    rw [abs_le,initial_heat]
    constructor <;> linarith only [(abs_le.mp (heat_exact F hk hs)).1,
        (abs_le.mp (heat_exact F hk hs)).2,sq_nonneg k,sq_le_sq' (abs_le.mp hk).1 (abs_le.mp hk).2]
  have h := abs_le.mp h
  rw [Sweep.heat,Sweep.heat,F.ray.start] at h
  have ht := F.ray.nonneg hs
  simp only [RadialPhase.instant,Tilt.weight,Tilt.gravity,
    show innerMass mass = 1/2 by norm_num [mass,innerMass],
    F.trial.start_speed,norm_smul_of_nonneg (zero_le_one.trans F.trial.fast),axis_norm,mul_one] at h
  have h' (u : ℝ) (hu : 0 ≤ u) :
      |outside mass (F.f u) - 1/rho mass F.f u| ≤ 1/100000000 :=
    deviation (F.trial.tail.apart hu) (extent F.trial hu) (F.trial.short hu)
  have h₁ := h' 0 le_rfl
  rw [initial_radius F.trial.run] at h₁
  have hx := abs_le.mp h₁
  have hy := abs_le.mp (h' _ ht)
  have hz := abs_le.mp (slow_cross F.trial ht)
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2,hx.1,hx.2,hy.1,hy.2,hz.1,hz.2]


def cruise : ℝ := 993981891/10^9

lemma cruise_pos : 0 < cruise := by norm_num [cruise]

lemma cruise_law (hk : |k| ≤ 1/100000) (hp : p ≤ 1+3/10^10) (hs : 0 ≤ s) :
    |radialSpeed mass F.f (F.α s)^2-cruise^2-6/Moments.track F s| ≤ 13/10^8 := by
  have hm := abs_le.mp (outer_control F hk hs)
  have ht := F.trial.fast
  have h₂ := sq_le_sq' (show -(1+3/10^10) ≤ p by linarith only [ht]) hp
  rw [abs_le,cruise,Moments.track,show 6/rho mass F.f (F.α s) =
    6*(1/rho mass F.f (F.α s)) by ring]
  constructor <;> linarith only [hm.1,hm.2,one_le_pow₀ ht (n:=2),h₂]

end Tidal.Shooting.Precise

end ThreeBody.Space
