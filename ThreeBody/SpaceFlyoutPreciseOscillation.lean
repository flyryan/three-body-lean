module

public import ThreeBody.SpaceFlyoutPreciseParts

/-! # Nanoscopic drift of the inner energy and eccentricity vector -/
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
def shapeVector (s : ℝ) := lenz mass F.f (F.α s)

lemma rate_bound (s : ℝ) :
    ‖Moments.track F s^3 • (F.point s).dh - 2/25*F.radius s*F.radial s‖ =
      |⟪impulse F.f (F.α s),stretch (F.f (F.α s))⟫ -
        2/25*F.radius s*F.radial s| := by
  rw [Real.norm_eq_abs,Point.dh,Sweep.point,observed_F,stretch,real_inner_smul_right]
  rfl

lemma vector_rate (hs : 0 ≤ s) : HasDerivAt (shapeVector F) (F.point s).da s :=
  (F.trial.system F.ray hs).vector

lemma vector_scale (s : ℝ) : Moments.track F s^3 • (F.point s).da =
    reaction 2 (pair (F.f (F.α s))) (impulse F.f (F.α s)) (stretch (F.f (F.α s))) := by
  rw [Point.da,Sweep.point,observed_F,stretch]
  change size (F.f (F.α s))^3 • reaction 2 (pair (F.f (F.α s))) (impulse F.f (F.α s))
    (Bounds.field mass (F.f (F.α s))) = _
  simp only [reaction,real_inner_smul_right]
  module

lemma heat_exact (hk : |k| ≤ 1/100000) (hs : 0 ≤ s) :
    |F.heat s+2| ≤ 15/10^10 := by
  have h : ‖F.heat s-F.heat 0‖ ≤ 2*(49/1000)/500^3+(32/100000)/495000 := by
    apply by_parts F (W:=fun t => 1/25*F.radius t^2) (by norm_num) _ _ hs
    · intro t ht
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      linarith only [pow_le_pow_left₀ (F.size ht).1 (F.size ht).2 2]
    intro t ht
    have hw : HasDerivAt (fun t => 1/25*F.radius t^2) (2/25*F.radius t*F.radial t) t := by
      convert! ((F.radius_rate ht).pow 2).const_mul (1/25) using 1
      norm_num;ring
    refine ⟨_,_,Steps.work_rate F ht,hw,?_⟩
    rw [rate_bound]
    exact energy_flux F.trial hk (F.ray.nonneg ht)
  rw [Real.norm_eq_abs,initial_heat] at h
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2,sq_nonneg k,
    sq_le_sq' (abs_le.mp hk).1 (abs_le.mp hk).2]

lemma shape_exact (hk : |k| ≤ 1/100000) (hs : 0 ≤ s) :
    ‖shapeVector F s + base‖ ≤ 7/10^9 := by
  have h : ‖shapeVector F s - shapeVector F 0‖ ≤ 2*(32/100)/500^3+(8/10000)/495000 := by
    apply by_parts F (W:=fun t => (-(6/25)*F.radius t^3) • normal) (by norm_num) _ _ hs
    · intro t ht
      rw [norm_smul,Real.norm_eq_abs,normal_norm,mul_one,abs_le]
      have hr := (F.size ht).1
      constructor <;> linarith only [pow_le_pow_left₀ hr (F.size ht).2 3,pow_nonneg hr 3]
    intro t ht
    have hw : HasDerivAt (fun t => (-(6/25)*F.radius t^3) • normal)
        ((-(18/25)*F.radius t^2*F.radial t) • normal) t := by
      apply HasDerivAt.smul_const
      convert! ((F.radius_rate ht).pow 3).const_mul (-(6/25)) using 1
      norm_num;ring
    refine ⟨_,_,vector_rate F ht,hw,?_⟩
    rw [vector_scale]
    exact normal_flux F.trial hk (F.ray.nonneg ht)
  have h₀ : shapeVector F 0 = (k^2/2-1) • base := by
    rw [shapeVector,F.ray.start]
    exact congrArg Point.a F.trial.initial_value
  rw [show shapeVector F s + base = shapeVector F s - shapeVector F 0 +
    (k^2/2) • base by rw [h₀];module]
  apply (norm_add_le _ _).trans
  rw [norm_smul_of_nonneg (by positivity),base_norm]
  linarith only [h,sq_le_sq' (abs_le.mp hk).1 (abs_le.mp hk).2]

end Tidal.Shooting.Precise

end ThreeBody.Space
