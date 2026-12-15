module

public import ThreeBody.SpaceFlyoutMomentsCubic

/-! # A two-sided speed estimate with the monopole correction retained -/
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
lemma speed_bounds {u : ℝ} (hp : 1 ≤ p) (hq : p ≤ 1000001/1000000)
    (hr : 500 ≤ R) (hu : 0 ≤ u)
    (hc : |u^2 - p^2 + 6*(1/500 - 1/R)| ≤ 1/100000) :
    99397/100000+3/R ≤ u ∧ u ≤ 99399/100000+(302/100)/R := by
  have hR : 0 < R := by linarith only [hr]
  have hm := one_div_le_one_div_of_le (by norm_num) hr
  have ha : 0 < 1/R := by positivity
  rw [show 3/R = 3*(1/R) by ring,show 302/100/R = 302/100*(1/R) by ring]
  obtain ⟨hl,hh⟩ := abs_le.mp hc
  constructor
  · apply le_of_sq_le_sq _ hu
    linarith only [hl,one_le_pow₀ hp (n:=2),ha,mul_le_mul_of_nonneg_right hm ha.le]
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [hh,pow_le_pow_left₀ (zero_le_one.trans hp) hq 2,ha,sq_nonneg (1/R)]

lemma speed_log (hu : p ≤ 1000001/1000000) (hs : 0 ≤ s) :
    0 ≤ radialSpeed mass F.f (F.α s) - 99397/100000 -
      299/100*(radialSpeed mass F.f (F.α s) / track F s) ∧
    0 ≤ 99399/100000 + 304/100*(radialSpeed mass F.f (F.α s) / track F s) -
      radialSpeed mass F.f (F.α s) := by
  have hp := F.trial.fast
  have hr : 500 ≤ track F s := extent F.trial (F.ray.nonneg hs)
  obtain ⟨ha,hb⟩ := pace_control F hs
  have hb' : 299/100*radialSpeed mass F.f (F.α s) ≤ 3 := by linarith only [hb,hu]
  have ha' : 302/100 ≤ 304/100*radialSpeed mass F.f (F.α s) := by linarith only [ha,hp]
  obtain ⟨h₁,h₂⟩ := speed_bounds hp hu hr (by linarith only [ha,hp]) (exterior_work F hs)
  have ht := (track_pos F hs).le
  have hx := div_le_div_of_nonneg_right hb' ht
  have hy := div_le_div_of_nonneg_right ha' ht
  rw [←mul_div_assoc,←mul_div_assoc]
  constructor <;> linarith only [h₁,h₂,hx,hy]

end Tidal.Shooting.Moments

end ThreeBody.Space
