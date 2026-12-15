module

public import ThreeBody.SpatialSightWindow

/-! # An escaping body can repeatedly approach a fixed companion -/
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
structure Margin (M : Masses) (b c u h : ℝ) : Prop where
  positive : 0 < u
  swing : u*b ≤ 99/100*gm M
  first : c+h < right M*u
  second : c+h < left M*u

theorem reversal (g : Comparison M f X Y W T) (hp : sideOn X Y W)
    (hb : ‖moment (X 0) (Y 0)‖ ≤ b) (hw : ‖W‖ ≤ c) (hm : Margin M b c u h) :
    inward f .AB .AC T h ∨ inward f .AC .AB T h := by
  have hv := g.leaving
  rcases large_projection g hp hb hm.positive hm.swing with ⟨s,hs⟩|⟨s,hs⟩
  · left
    apply approach g (i:=.AB) (j:=.AC) (Flyout.first M) (Flyout.second M) (t:=s)
    · unfold profileAt
      linarith only [hw,hm.first,mul_le_mul_of_nonneg_left hs (Flyout.right_pos M).le]
    unfold profileAt
    linarith only [hv,hw,hm.second,mul_le_mul_of_nonneg_left hs (Flyout.left_pos M).le]
  right
  apply approach g (i:=.AC) (j:=.AB) (Flyout.second M) (Flyout.first M) (t:=s)
  · unfold profileAt
    linarith only [hw,hm.second,mul_le_mul_of_nonneg_left hs (Flyout.left_pos M).le]
  unfold profileAt
  linarith only [hv,hw,hm.first,mul_le_mul_of_nonneg_left hs (Flyout.right_pos M).le]

end Tidal.Sight

end ThreeBody.Space
