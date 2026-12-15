module

public import ThreeBody.SpatialSightReversal
public import ThreeBody.SpatialPassageFirst
public import ThreeBody.SpatialPassageSecond

/-! # Joint observations from a finite measurement -/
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
open ThreeBody.Space.Tidal.Passage (initialSpin Reading Measured Bands)
open Flyout (innerMass outerMass)

/-- A single limiting period witnesses the speed sweeps, recession of both
companions, and return towards one of them with a fixed positive margin.
Neither long side has a limiting signed or unsigned rate of change. -/
structure Repeated (M : Masses) (r l h v : ℝ) (Q V : Triple3) (f : ℝ → Triple3) : Prop
    extends Measured M r l h Q V f where
  motion : ∃ X Y W T, Comparison M f X Y W T ∧
    (∀ᶠ t in atTop, Passage.Sweep f l h t T) ∧ receding f T ∧
    (inward f .AB .AC T v ∨ inward f .AC .AB T v)
  no_rates : ∀ i, i = Side.AB ∨ i = Side.AC →
    ¬ settles (change f i) ∧ ¬ settles (fun t => |change f i t|)

theorem observe {z : Bounds M} (hr : 0 < r) (he : M.energyOf Q V ≤ e)
    (hw : Measured M r l h Q V f) (hf : Reading z (f S) (deriv f S) a b)
    (hs : Bands M e a b c l h) (hm : Margin M b c u v)
    (hk : ‖initialSpin M Q V‖ ≤ ratio M*z.j/10) :
    Repeated M r l h v Q V f := by
  obtain ⟨X,Y,W,T,g,ht⟩ := hw.repeated
  have hE : ∀ᶠ t in atTop, M.energyOf (f t) (deriv f t) ≤ e := by
    filter_upwards with t
    have ho := (hw.clearance t).ordinary hr
    exact ((hw.maximal.flight.laws t (mem_univ t)).regular ho).1.le.trans he
  have hu := Passage.envelope hw.maximal (mem_univ S) hf
  have hj := Passage.readings g hu 0
  have hW : ‖W‖ ≤ c := by
    apply (sq_le_sq₀ (norm_nonneg _) hs.positive).mp
    apply le_of_mul_le_mul_left _ (Flyout.outer_pos M)
    linarith only [Passage.total_cost g hE,hs.energy,
      mul_le_mul_of_nonneg_left hj.1 (Flyout.inner_pos M).le]
  have hp := inclination g hw.toWitness hr hf.check hk
  refine ⟨hw,⟨X,Y,W,T,g,ht,outward g,reversal g hp hj.2 hW hm⟩,?_⟩
  rintro i (rfl|rfl)
  · exact moving g hp (Flyout.right_pos M).ne' (Flyout.first M)
  exact moving g hp (neg_ne_zero.mpr (Flyout.left_pos M).ne') (Flyout.second M)

end Tidal.Sight

end ThreeBody.Space
