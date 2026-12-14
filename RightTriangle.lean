module

public import ThreeBody.SpaceFlyoutPythagorean
public import ThreeBody.SpaceFlyoutCompare
import RightProof.Complete

/-! # The exact 36–77–85 problem and the surrounding spatial family -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Newton.Pythagoras

/-- The masses, gravitational constant and physical clock are unscaled.
This proof has no hypothesis about a trajectory or a numerical certificate. -/
theorem at_rest :
    ∃! F : ℝ → Triple3, Flyout.Permanent system 67 (1/1000) (1/324) 14 57 4 initial 0 F :=
  checked.rest

/-- The 18 coordinates are independent. Both time directions use the
same 410 checked steps, applied in one direction to the reversed data. -/
theorem spatial_perturbations {Q V : Triple3} (hp : Perturbed Q V) :
    ∃! F : ℝ → Triple3, Flyout.Permanent system 67 (1/1000) (1/324) 14 57 4 Q V F :=
  checked.spatial hp

/-- The alternative criterion uses the full spatial angular momentum.
The second conjunct preserves the constants of the original work test. -/
theorem two_checks {D : Set ℝ} {F : ℝ → Triple3} {Q V : Triple3} (hp : Perturbed Q V)
    (H : MaximalFlight system Q V D F) :
    alternative.Future F D 67 ∧
    (let s := ‖Flyout.offset system (F 67)‖ - 14
     let δ := (Flyout.speed system (F 67) (deriv F 67))^2/2 - 198/s
     0 < s ∧ 0 < Flyout.speed system (F 67) (deriv F 67) ∧ 0 < δ ∧
       Tidal.specific system (F 67) (deriv F 67) + 36*√(2*162*14)/(√(2*δ)*s^2) < -(162/14)) := by
  obtain ⟨_,hx,hv⟩ := checked.arrive hp H
  exact ⟨checked.alternative_future hp H,original_allowance hx hv⟩

end ThreeBody.Space.Newton.Pythagoras
