module

public import ThreeBody.SpatialPassageRanges

/-! # How the two endpoints of the speed range can be certified -/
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
open Flyout (innerMass outerMass)
variable {X Y : ℝ → E}

/-- Bounds that put the two limiting relative speeds below l at one
common phase and above h at another common phase. -/
structure Bands (M : Masses) (e a b c l h : ℝ) : Prop where
  positive : 0 ≤ c
  energy : e + innerMass M*a ≤ outerMass M*(c^2/2)
  smallB : right M * lowSpeed M a b + c < l
  smallC : left M * lowSpeed M a b + c < l
  largeB : h < right M * highSpeed M a b - c
  largeC : h < left M * highSpeed M a b - c
  smallPair : lowSpeed M a b < l
  largePair : h < highSpeed M a b
  gap : l < h

lemma near_slow (hW : ‖W‖ ≤ c) (hy : ‖y‖ ≤ a) (hb : |k| *a+c < l) :
    ‖W+k • y‖ < l := by
  linarith only [(abs_le.mp (compare_norm W y k)).2,hW,hb,
    mul_le_mul_of_nonneg_left hy (abs_nonneg k)]

lemma near_fast (hW : ‖W‖ ≤ c) (hy : b ≤ ‖y‖) (hb : h < |k| *b-c) :
    h < ‖W+k • y‖ := by
  linarith only [(abs_le.mp (compare_norm W y k)).1,hW,hb,
    mul_le_mul_of_nonneg_left hy (abs_nonneg k)]

variable (g : Comparison M f X Y W T)
include g

theorem endpoints (he : ∀ᶠ t in atTop, M.energyOf (f t) (deriv f t) ≤ e)
    (hu : Envelope M f a b) (hs : Bands M e a b c l h) :
    (∃ t, ‖Y t‖ < l ∧ ‖W+right M • Y t‖ < l ∧ ‖W+(-left M) • Y t‖ < l) ∧
    (∃ t, h < ‖Y t‖ ∧ h < ‖W+right M • Y t‖ ∧ h < ‖W+(-left M) • Y t‖) := by
  have hw : ‖W‖ ≤ c := by
    apply (sq_le_sq₀ (norm_nonneg _) hs.positive).mp
    apply le_of_mul_le_mul_left _ (Flyout.outer_pos M)
    linarith only [total_cost g he,hs.energy,mul_le_mul_of_nonneg_left
      (readings g hu 0).1 (Flyout.inner_pos M).le]
  obtain ⟨⟨u,hu⟩,v,hv⟩ := binary_speeds g hu
  refine ⟨⟨u,hu.trans_lt hs.smallPair,near_slow hw hu ?_,near_slow hw hu ?_⟩,
    ⟨v,hs.largePair.trans_le hv,near_fast hw hv ?_,near_fast hw hv ?_⟩⟩
  · rw [abs_of_pos (Flyout.right_pos M)]
    exact hs.smallB
  · rw [abs_neg,abs_of_pos (Flyout.left_pos M)]
    exact hs.smallC
  · rw [abs_of_pos (Flyout.right_pos M)]
    exact hs.largeB
  rw [abs_neg,abs_of_pos (Flyout.left_pos M)]
  exact hs.largeC

end Tidal.Passage

end ThreeBody.Space
