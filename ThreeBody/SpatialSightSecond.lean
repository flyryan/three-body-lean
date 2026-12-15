module

public import ThreeBody.SpatialSightObserve

/-! # Repeated approach faster than twenty-two in the second box -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Sight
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

open ThreeBody.Space.Tidal.Passage (Comparison Side distance vector rate)
open Beyond (ratio)
variable {X Y : ℝ → E} {p q : E}
open Newton.Pythagoras

theorem second_margin : Margin system (11/4) (47/10) 58 22 := by
  constructor <;> norm_num [gm, right, left, system]

theorem second (cert : Route firstBox finalBox) (hp : Perturbed Q V) :
    ∃! f, Repeated system (1/1000) 5 50 22 Q V f := by
  obtain ⟨f,hw,hf⟩ := Passage.second_triangle cert hp
  obtain ⟨_,hq,hv⟩ := cert.arrive hp hw.maximal
  have hb : noise ≤ 1/10000000 := by norm_num [noise]
  have hr : ratio system ≤ 2 := by norm_num [ratio,left,right,Masses.total,system]
  refine ⟨f,observe (by norm_num) hp.energy hw (Passage.second_reading hq hv)
    Passage.second_bands second_margin ?_,fun _ h => hf _ h.toMeasured⟩
  apply (Passage.box_bound hb hp.position hp.velocity Passage.right_size hr).trans
  norm_num [ratio,alternative,left,right,Masses.total,system]

end Tidal.Sight

end ThreeBody.Space
