module

public import ThreeBody.SpaceFlyoutMomentsData

/-! # Virial primitives in a clock that is regular at contact -/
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
/- At a collision the physical velocity of the inner pair is not defined.
These identities concern derivatives in the regularized clock instead. -/

lemma first_law (hs : 0 ≤ s) :
    HasDerivAt (fun t => A F.f (F.α t)) (F.radius s *
      (15/2-12*F.radius s^2 + C F.f F.trial.leg.e (F.α s))) s := by
  change HasDerivAt (fun t => Kick.first (F.radius t) (F.spin t) (F.radial t))
    (F.radius s * (15/2-12*F.radius s^2 + defect (F.radius s) (F.spin s) (F.radial s)
      (F.heat s) (F.flux s) (drive (F.f (F.α s))))) s
  have hd := F.radius_rate hs
  have hj := Steps.turn_rate F hs
  convert! (((hd.pow 2).add (hd.const_mul (5/4))).add
    ((hj.pow 2).const_mul (5/8))).mul (F.radial_rate hs) using 1
  simp only [Sweep.force,defect,Kick.weight,Pi.add_apply,Pi.pow_apply]
  linear_combination -(2*F.radius s+5/4) * squares F hs

lemma second_law (hs : 0 ≤ s) :
    HasDerivAt (fun t => B₂ F.f (F.α t)) (F.radius s *
      Kick.two (F.radius s) (F.spin s) (F.radial s)) s := by
  change HasDerivAt (fun t => Kick.second (F.radius t)) _ s
  have hd := F.radius_rate hs
  convert! ((hd.pow 4).div_const 4).add ((hd.pow 3).const_mul (5/12)) using 1
  simp only [Kick.two,Kick.first,Kick.weight]
  ring

lemma transfer {u W : ℝ} (hR : 0 < R) :
    r*W + (-(9/10)*adjustRate p R u/R^3)*r +
      3/25*((r*(15/2-12*r^2+c) - 3*(u*r)*a/R)/R^3 +
      (3*p*(r*d)/R-12*p*(u*r)*b/R^2)/R^3) =
    r*(totalError p R u r W a b d c / R^3) := by
  rw [←Kick.cancel hR]
  ring

end Tidal.Shooting.Moments

end ThreeBody.Space
