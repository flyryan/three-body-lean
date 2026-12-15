module

public import ThreeBody.SpaceFlyoutCoulombLaunchCases

/-! # A positive-energy test with an arbitrarily small change in direction -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection.Cycle (labels masses)
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}
open Ejection
open Enclosures hiding Point point
variable {p : Problem}
open Ejection.Cycle (energy)

namespace Example

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
lemma twin_check : ∃ ha : across.Valid, ∃ hb : towards.Valid,
    (across.parameters ha).energy across.X across.V = .gt ∧
    (across.parameters ha).size across.V = (towards.parameters hb).size towards.V ∧
    quick across 0 = some true ∧ quick towards 0 = some false := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  decide +kernel

theorem twins : ∃ ha : across.Valid, ∃ hb : towards.Valid,
    0 < across.initialEnergy ha ∧ across.initialEnergy ha = towards.initialEnergy hb ∧
    Split across true ∧ Split towards false := by
  obtain ⟨ha,hb,he,hs,h₁,h₂⟩ := twin_check
  refine ⟨ha,hb,?_,?_,verdict h₁,verdict h₂⟩
  · rw [Problem.initialEnergy,across.parameters_ok ha]
    exact ((across.parameters ha).ordinary_energy across.V
      (across.distinct ha)).2.2.mp he
  have h : (across.system ha).physical.spread (Search.realize across.V) =
      (towards.system hb).physical.spread (Search.realize towards.V) := by
    rw [across.parameters_ok ha,towards.parameters_ok hb]
    exact ((across.parameters ha).size_cast across.V).symm.trans
      ((congrArg Rat.cast hs).trans ((towards.parameters hb).size_cast towards.V))
  rw [Problem.initialEnergy,Problem.initialEnergy,Masses.energyOf,Masses.energyOf,h]
  rfl

end Example

end Tidal.LongRange

end ThreeBody.Space
