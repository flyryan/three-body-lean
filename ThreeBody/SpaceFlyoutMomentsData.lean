module

public import ThreeBody.SpaceFlyoutMomentsLimits

/-! # Pointwise data valid at collisions and between them -/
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
lemma data (hk : |k| ≤ 1/100000) (hs : 0 ≤ s) :
    Limits (F.radius s) (F.spin s) (F.radial s) (F.heat s) (F.flux s)
      (drive (F.f (F.α s))) := by
  have ht := F.ray.nonneg hs
  have h := F.trial
  have hc := h.clear ht
  have hb : 121/50 / clearance mass 2 F.f (F.α s)^3 ≤ 1/40000000 := by
    refine (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 121/50)
      (by norm_num : (0:ℝ) < 498^3) (pow_le_pow_left₀ (by norm_num) hc 3)).trans ?_
    norm_num
  refine ⟨(F.size hs).1,(F.size hs).2,little_spin h hk ht,h.radial ht,thermal F hk hs,?_,?_⟩
  · apply (abs_real_inner_le_norm _ _).trans
    apply (mul_le_mul (h.short ht) (Shift.Cost.perturb h ht) (norm_nonneg _) (by norm_num)).trans
    rw [←mul_div_assoc]
    norm_num
    exact hb
  · exact (Slow.component _).trans ((Shift.Cost.torque_size h ht).trans hb)

lemma squares (hs : 0 ≤ s) : F.radial s^2 =
    2*F.heat s*F.radius s^2+4*F.radius s-F.spin s^2 := by
  have h : F.spin s^2 + F.radial s^2 = 4*F.radius s+2*F.heat s*F.radius s^2 :=
    F.trial.areas (F.ray.nonneg hs)
  linarith only [h]

end Tidal.Shooting.Moments

end ThreeBody.Space
