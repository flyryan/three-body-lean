module

public import ThreeBody.SpatialPassageGrowth

/-! # Positive speed limits and the exact circle condition -/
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
variable {X Y : ℝ → E} (g : Comparison M f X Y W T)
include g

lemma positive (h : Circle X W) (k : ℝ) (t : ℝ) : 0 < ‖W+k • Y t‖ := by
  apply norm_pos_iff.mpr
  intro hn
  have hh := congrArg (fun z => ⟪W,z⟫) hn
  rw [inner_add_right,real_inner_smul_right,normal_speed g h,real_inner_self_eq_norm_sq,
    mul_zero,add_zero,inner_zero_right] at hh
  exact (pow_pos g.leaving 2).ne' hh

lemma positive_limit (h : Circle X W) (k : ℝ) (i : Side)
    (hs : ∀ V, vector i V = Flyout.offset M V + k • pair V)
    (hi : speedLimit f i) : Individual.fast f i := by
  obtain ⟨c,hc⟩ := (speed_test g k i hs).mp hi
  have ht := (translate g k i hs).add_const c
  exact ⟨c,(hc 0) ▸ positive g h k 0,by simpa only [hc,sub_add_cancel,zero_add] using! ht⟩

/-- In an escape with a regular limiting binary, the speed-based version
of the seven cases covers exactly the circles perpendicular to the exit ray. -/
theorem listed_iff : Individual.Listed f ↔ Circle X W := by
  have hl := regular_lengths g
  refine ⟨fun h => (two_limits g).mp (Individual.necessary hl h),fun hc => ?_⟩
  obtain ⟨hb,hd⟩ := (two_limits g).mpr hc
  refine Or.inr (Or.inr (.inl ⟨.BC,hl.1,?_⟩))
  intro i hi
  cases i
  · exact (hi rfl).elim
  · exact ⟨(far_sides hl).1,positive_limit g hc (right M) .AB (Flyout.first M) hb⟩
  exact ⟨(far_sides hl).2,positive_limit g hc (-left M) .AC (Flyout.second M) hd⟩

end Tidal.Passage

end ThreeBody.Space
