module

public import ThreeBody.SpaceFlyoutStepsSupport

/-! # Momentum and binding increments in the common regularized clock -/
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

lemma turn_rate (hs : 0 ≤ s) : HasDerivAt F.spin
    (F.radius s * drive (F.f (F.α s))) s := by
  rw [mul_comm]
  exact (F.trial.signed_rate (F.ray.nonneg hs)).comp s (F.ray.rate s hs)

lemma work_rate (hs : 0 ≤ s) :
    HasDerivAt F.heat (F.point s).dh s := (F.trial.system F.ray hs).energy

lemma common (hs : s ∈ Icc (F.tick n) (F.tick (n+1))) :
    (121/50)/clearance mass 2 F.f (F.α s)^3 ≤ 3/weight F n^3 := by
  have hw := weight_pos F n
  have ha := (control F hs).1
  apply le_trans (div_le_div_of_nonneg_left (by norm_num)
    (pow_pos (by positivity : 0 < 49/50*weight F n) 3) (pow_le_pow_left₀ (by positivity) ha 3))
  field_simp
  norm_num

lemma turn_bound (hs : s ∈ Icc (F.tick n) (F.tick (n+1))) :
    |F.radius s * drive (F.f (F.α s))| ≤ 4/weight F n^3 := by
  have h₀ := (F.tick_nonneg n).trans hs.1
  have ht := F.ray.nonneg h₀
  have hu := (Shooting.component _ 2).trans ((Shift.Cost.torque_size F.trial ht).trans (common F hs))
  rw [abs_mul,abs_of_nonneg (F.size h₀).1]
  apply (mul_le_mul (F.size h₀).2 hu (abs_nonneg _) (by norm_num)).trans
  have hw := weight_pos F n
  field_simp
  norm_num

lemma energy_bound (hs : s ∈ Icc (F.tick n) (F.tick (n+1))) :
    |(F.point s).dh| ≤ 3/weight F n^3 := by
  have ht := F.ray.nonneg ((F.tick_nonneg n).trans hs.1)
  rw [Point.dh,Sweep.point,observed_F]
  apply (abs_real_inner_le_norm _ _).trans
  apply (mul_le_mul (F.trial.moderate ht) (Shift.Cost.perturb F.trial ht)
    (norm_nonneg _) (by norm_num)).trans
  apply le_trans _ (common F hs)
  exact le_of_eq (by ring)

end Tidal.Shooting.Steps

end ThreeBody.Space
