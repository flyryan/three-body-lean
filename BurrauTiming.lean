module

public import BurrauKernel
public import ThreeBody.SpatialBurrauJoint

/-! # How quickly the inner pair traces the limiting ellipse -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Burrau

open Newton.Radix

/-- The same limiting ellipse is covered within every two-unit window.
There are no numerical hypotheses on the exact orbit. -/
theorem two_units :
    ∃! F, Permanent Seven.initial 0 F ∧ Late F ∧ ∃ A B, Follows F 72 A B ∧
      ∀ s ≥ 72, ShortWindow F A B s (194400/(28+(s-72))^2) :=
  ReachesBox.both_estimates (ε:=1/(2:ℚ)^1200) (fun H hb => checked.near H hb)
    (Nearby.base (by positivity) witness_radius)

theorem two_units_spatial {Q V : Triple3}
    (hp : Newton.Family.Box9 (1/2^1200) Q Seven.initial)
    (hv : Newton.Family.Box9 (1/2^1200) V 0) :
    ∃! F, Permanent Q V F ∧ Late F ∧ ∃ A B, Follows F 72 A B ∧
      ∀ s ≥ 72, ShortWindow F A B s (194400/(28+(s-72))^2) := by
  apply ReachesBox.both_estimates (ε:=1/(2:ℚ)^1200) (fun H hb => checked.near H hb)
  exact ⟨witness_radius,by push_cast; exact hp,by push_cast; exact hv⟩

end ThreeBody.Space.Burrau
