module

public import ThreeBody.SpatialPassageThreshold
public import ThreeBody.SpaceFlyoutInstant
public import ThreeBody.SpaceFlyoutDelay
public import ThreeBody.SpaceFlyoutPythagorean

/-! # Small initial angular momentum under independent perturbations -/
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
open Beyond (ratio)
open Newton.Family (Box9)

lemma relative_norm (M : Masses) (hp : ‖P‖ ≤ a) :
    ‖Flyout.offset M P‖ ≤ 2*a ∧ ‖pair P‖ ≤ 2*a := by
  rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff] at hp
  have hl := (Flyout.left_pos M).le
  have hr := (Flyout.right_pos M).le
  rw [Flyout.offset_eq]
  constructor
  · rw [two_mul]
    refine (norm_sub_le _ _).trans (add_le_add hp.1 ((norm_add_le _ _).trans ?_))
    rw [norm_smul_of_nonneg hl,norm_smul_of_nonneg hr]
    apply (add_le_add (mul_le_mul_of_nonneg_left hp.2.1 hl)
      (mul_le_mul_of_nonneg_left hp.2.2 hr)).trans
    rw [←add_mul,Flyout.split,one_mul]
  exact (norm_sub_le _ _).trans ((add_le_add hp.2.2 hp.2.1).trans (two_mul a).ge)

lemma spin_bound (M : Masses) (hq : ‖Q‖ ≤ a) (hv : ‖V‖ ≤ b) :
    ‖initialSpin M Q V‖ ≤ 2*a*(2*b)+ratio M*(2*a*(2*b)) := by
  obtain ⟨h₁,h₂⟩ := relative_norm M hq
  obtain ⟨h₃,h₄⟩ := relative_norm M hv
  have hn := (norm_nonneg _).trans h₁
  refine (norm_add_le _ _).trans (add_le_add ((moment_le _ _).trans
    (mul_le_mul h₁ h₃ (norm_nonneg _) hn)) ?_)
  rw [norm_smul_of_nonneg (Beyond.ratio_pos M).le]
  exact mul_le_mul_of_nonneg_left ((moment_le _ _).trans
    (mul_le_mul h₂ h₄ (norm_nonneg _) hn)) (Beyond.ratio_pos M).le

lemma box_bound (h : r ≤ 1/10000000) (hp : Box9 r Q P) (hv : Box9 r V 0)
    (hz : ‖P‖ ≤ 99) (hm : ratio M ≤ 2) : ‖initialSpin M Q V‖ ≤ 1/1000 := by
  have hq : ‖Q‖ ≤ 100 := by linarith only [norm_le_norm_sub_add Q P,hp.norm,h,hz]
  have he : ‖V‖ ≤ 2/10000000 := by
    have ht := hv.norm
    rw [sub_zero] at ht
    linarith only [ht,h]
  exact (spin_bound M hq he).trans (by linarith only [hm])

end Tidal.Passage

end ThreeBody.Space
