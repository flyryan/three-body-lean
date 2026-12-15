module

public import ThreeBody.SpatialPassagePositive

/-! # Arbitrarily fast ordinary passages even with recurrent collisions -/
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
/-- At an arbitrarily late ordinary instant the velocity inside a
degenerating binary exceeds any bound, even if exact contacts recur. -/
theorem spike (g : Clock M f) (T K : ℝ) :
    ∃ t > T, g.T ≤ t ∧ Sundman.ordinary (f t) ∧ K < ‖pair (deriv f t)‖ := by
  let F (t : ℝ) := 2*gm M + 2*instant M g.e f t*lengthAt f t - lengthAt f t*K^2
  have hl : Tendsto F (minima f) (𝓝 (2*gm M)) := by
    simpa only [zero_mul,sub_zero] using!
      (Average.denominator g).sub ((Average.length_limit g).mul_const (K^2))
  have := Average.late_minima g
  obtain ⟨t,ht,hu⟩ := (((eventually_gt_atTop (max T g.T)).filter_mono
    (minima_top (f:=f))).and (hl.eventually (lt_mem_nhds (mul_pos two_pos (gm_pos M))))).exists
  have hh := (max_lt_iff.mp ht).2.le
  have hc : ContinuousAt F t :=
    (continuousAt_const.add ((continuousAt_const.mul (g.instant_cont hh)).mul
      (g.length_cont hh))).sub ((g.length_cont hh).mul continuousAt_const)
  have he : ∀ᶠ s in 𝓝[≠] t, max T g.T < s ∧ 0 < F s :=
    mem_nhdsWithin_of_mem_nhds (inter_mem (lt_mem_nhds ht) (hc.eventually (lt_mem_nhds hu)))
  obtain ⟨s,ho,hs,hf⟩ := ((g.physical hh).isolated.and he).exists
  obtain ⟨hT,hg⟩ := max_lt_iff.mp hs
  have hr : 0 < lengthAt f s := norm_pos_iff.mpr ((ordinary_edges _).mp ho).2.1
  have hz : F s = lengthAt f s * (‖pair (deriv f s)‖^2-K^2) := by
    unfold F
    rw [RadialPhase.instant_eq (g.physical hg.le) ho,specific,
      show ‖pair (f s)‖ = lengthAt f s by rfl]
    field_simp
    ring
  rw [hz,mul_pos_iff_of_pos_left hr,sub_pos] at hf
  exact ⟨s,hT,hg.le,ho,(le_abs_self K).trans_lt ((sq_lt_sq.mp hf).trans_eq
    (abs_of_nonneg (norm_nonneg _)))⟩

end Tidal.Passage

end ThreeBody.Space
