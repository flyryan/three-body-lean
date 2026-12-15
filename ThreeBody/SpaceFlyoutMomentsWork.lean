module

public import ThreeBody.SpaceFlyoutMomentsHeat

/-! # Calibrated radial velocity including collision instants -/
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
open Flyout (innerMass)
open Tidal.RadialPhase (outside)
lemma exterior_work (hs : 0 ≤ s) :
    |radialSpeed mass F.f (F.α s)^2 - p^2 + 6*(1/500 - 1/rho mass F.f (F.α s))| ≤ 1/100000 := by
  have h := abs_le.mp (tiny_change F hs)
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

lemma velocity (hs : 0 ≤ s) :
    |radialSpeed mass F.f (F.α s) - p| ≤ 61/10000 :=
  speed_bound F.trial.fast (Shift.Cost.lower F.trial (F.ray.nonneg hs))
    (extent F.trial (F.ray.nonneg hs)) (exterior_work F hs)

lemma calibrated (hs : 0 ≤ s) :
    |adjustRate p (rho mass F.f (F.α s)) (radialSpeed mass F.f (F.α s)) - 1| ≤ 61/1000000 :=
  work_error F.trial.fast (Shift.Cost.lower F.trial (F.ray.nonneg hs))
    (extent F.trial (F.ray.nonneg hs)) (exterior_work F hs)

lemma pace_control (hs : 0 ≤ s) :
    9939/10000*p ≤ radialSpeed mass F.f (F.α s) ∧
      radialSpeed mass F.f (F.α s) ≤ 100001/100000*p := by
  have ht := F.ray.nonneg hs
  constructor
  · linarith only [(abs_le.mp (velocity F hs)).1,F.trial.fast]
  have he := (abs_le.mp (exterior_work F hs)).2
  have hp := F.trial.fast
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [he,one_div_le_one_div_of_le (by norm_num) (extent F.trial ht),
    one_le_pow₀ hp (n:=2)]

end Tidal.Shooting.Moments

end ThreeBody.Space
