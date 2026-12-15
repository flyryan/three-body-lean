module

public import ThreeBody.SpatialPassageSecondReading
public import ThreeBody.SpatialPassageRight

/-! # Repeated crossings of the speed interval 5 to 50 -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Passage
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

open Flyout (left right)

open RadialPhase (Clock instant lenz pairing)
open Average (minima minima_top at_minima)
variable {m : ℕ}
open Newton.Pythagoras

/-- In the second box the same period-by-period statement holds with
a common low below 5 and a common high above 50. -/
theorem second_triangle (cert : Route firstBox finalBox) (hp : Perturbed Q V) :
    ∃! f, Measured system (1/1000) 5 50 Q V f := by
  obtain ⟨f,hw,hf⟩ := second_box cert hp
  obtain ⟨_,hq,hv⟩ := cert.arrive hp hw.maximal
  obtain ⟨ht,hd⟩ := (cert.detection hp hw.maximal).2.2 162 le_rfl
  exact ⟨f,measured (by norm_num) hp.energy hw (hd.hyperbolic ht hw.maximal)
    (second_reading hq hv) second_bands,fun _ h => hf _ h.toWitness⟩

end Tidal.Passage

end ThreeBody.Space
