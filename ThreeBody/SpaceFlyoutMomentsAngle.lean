module

public import ThreeBody.SpaceFlyoutMomentsStationary

/-! # A single combination measuring the physical time of a pass -/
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
/- Subtract radial position dotted with relative velocity from the usual
phase. The rate error then carries a factor equal to the inner radius,
even at a collision. -/
lemma angle_rate (hk : |k| ≤ 1/100000) (hs : 0 ≤ s) :
    |F.speed s-F.force s-4*F.radius s| ≤ 27/1000000*F.radius s := by
  have hd : |F.drive s| ≤ 101/10000000 := by
    rw [abs_le,Sweep.drive]
    have h := abs_le.mp (data F hk hs).effect
    have hm := abs_le.mp (thermal F hk hs)
    constructor <;> linarith only [hm.1,hm.2,h.1,h.2]
  have hc : |F.line s/F.power s+1| ≤ 13/5 := by
    apply (abs_add_le _ _).trans
    rw [abs_div,abs_of_pos (F.positive hs),abs_one]
    suffices |F.line s|/F.power s ≤ 8/5 by linarith
    rw [div_le_iff₀ (F.positive hs)]
    linarith only [F.line_band hs,(F.amplitude hs).1]
  rw [show F.speed s-F.force s-4*F.radius s =
    -((F.line s/F.power s+1)*F.drive s*F.radius s) by
      unfold Sweep.speed Sweep.force Sweep.drive;ring,abs_neg,abs_mul,abs_mul,
    abs_of_nonneg (F.size hs).1]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul hc hd (abs_nonneg _) (by norm_num)).trans (by norm_num)) (F.size hs).1

lemma elapsed (hk : |k| ≤ 1/100000) (ha : 0 ≤ a) (hb : a ≤ b)
    (hx : F.radial a = 0) (hy : F.radial b = 0) :
    (4-27/1000000)*(F.α b - F.α a) ≤ F.angle b - F.angle a ∧
    F.angle b - F.angle a ≤ (4+27/1000000)*(F.α b - F.α a) := by
  have hh := increase (p₀:=fun t => F.angle t-F.radial t-(4-27/1000000)*F.α t) hb (by
    intro t ht
    have hs := ha.trans ht.1
    have h : HasDerivAt F.α (F.radius t) t := F.ray.rate t hs
    exact ⟨_,((F.angle_rate hs).sub (F.radial_rate hs)).sub (h.const_mul _),
      by linarith only [(abs_le.mp (angle_rate F hk hs)).1]⟩)
  have hj := increase (p₀:=fun t => (4+27/1000000)*F.α t-(F.angle t-F.radial t)) hb (by
    intro t ht
    have hs := ha.trans ht.1
    have h : HasDerivAt F.α (F.radius t) t := F.ray.rate t hs
    exact ⟨_,(h.const_mul _).sub ((F.angle_rate hs).sub (F.radial_rate hs)),
      by linarith only [(abs_le.mp (angle_rate F hk hs)).2]⟩)
  constructor <;> linarith only [hh,hj,hx,hy]

end Tidal.Shooting.Moments

end ThreeBody.Space
