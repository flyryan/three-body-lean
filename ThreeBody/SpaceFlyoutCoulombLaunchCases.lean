module

public import ThreeBody.SpaceFlyoutCoulombScreen
public import ThreeBody.SpatialEndpointTime

/-! # Examples evaluated by kernel reduction alone -/
@[expose] public section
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

/-- Outward dilation of a 3-4-5 triangle, scaled to exactly zero energy. -/
def expanding : Problem :=
  ⟨3,4,5,1800/769,(![1,3,0],![-2,-1,0],![1,-1,0]),
    (![1,3,0],![-2,-1,0],![1,-1,0])⟩

/-- Vary the direction, leaving the speed and the energy unchanged. -/
def across : Problem := {normalKick tiny with V := (![0,2,tiny],0,0)}
def towards : Problem := {alongKick tiny with V := (![tiny,2,0],0,0)}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem zero_check : ∃ hp : expanding.Valid,
    (expanding.parameters hp).energy expanding.X expanding.V = .eq ∧
    expanding.staticFuture hp = true ∧ possible expanding = false ∧
    quick expanding 0 = none ∧ quick (relabel expanding) 0 = none ∧
    quick (relabel (relabel expanding)) 0 = none ∧ screen expanding 0 = some false := by
  refine ⟨by decide +kernel,?_⟩
  decide +kernel

theorem zero_motion : ∃ hp : expanding.Valid, expanding.initialEnergy hp = 0 ∧
    ∃ D f, expanding.Flight hp D f ∧ Ici 0 ⊆ D ∧ (shocks f).Finite := by
  obtain ⟨hp,he,ht,_,_,_,_,hr⟩ := zero_check
  obtain ⟨D,f,H⟩ := expanding.flight hp
  have hd := expanding.staticFuture_ok hp H ht
  refine ⟨hp,?_,D,f,H,hd,?_⟩
  · rw [Problem.initialEnergy,expanding.parameters_ok hp]
    exact ((expanding.parameters hp).ordinary_energy expanding.V
      (expanding.distinct hp)).2.1.mp he
  by_contra hi
  exact Bool.false_ne_true ((screen_sound hp H hr).mp ((collisions_iff H).mpr ⟨hd,hi⟩))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32000 in
theorem possible_checks :
    ([across,relabel across,relabel (relabel across),towards,
      relabel towards,relabel (relabel towards),expanding].map
      (fun p => screen p 0)) =
      [some true,some true,some true,some false,some false,some false,some false] := by
  decide +kernel

end Example

end Tidal.LongRange

end ThreeBody.Space
