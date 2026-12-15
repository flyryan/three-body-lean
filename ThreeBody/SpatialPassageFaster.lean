module

public import ThreeBody.SpatialPassageMutual

/-! # Unbounded speeds on a common sequence of close passes -/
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
lemma multiply_back {F : ℝ → ℝ} {v : ℝ} (hm : 0 < m) (hp : 0 < v)
    (hs : Tendsto (fun t => F t / t^m) (minima f) (𝓝 v)) :
    Tendsto F (minima f) atTop := by
  apply (hs.pos_mul_atTop hp ((tendsto_pow_atTop (α:=ℝ) hm.ne').mono_left minima_top)).congr'
  filter_upwards [(eventually_gt_atTop (0:ℝ)).filter_mono minima_top] with t ht
  exact div_mul_cancel₀ _ (pow_pos ht m).ne'

variable (g : Approach M f m C d W)
include g

theorem faster :
    Tendsto (fun t => ‖sideB (deriv f t)‖) (minima f) atTop ∧
      Tendsto (fun t => ‖sideC (deriv f t)‖) (minima f) atTop := by
  have hp := Real.sqrt_pos.mpr (div_pos (mul_pos two_pos (gm_pos M)) (gap_pos g))
  obtain ⟨hb,hc⟩ := both g
  exact ⟨multiply_back g.power (mul_pos (Flyout.right_pos M) hp) hb,
    multiply_back g.power (mul_pos (Flyout.left_pos M) hp) hc⟩

theorem spikes (T K : ℝ) :
    ∃ t > T, IsLocalMin (lengthAt f) t ∧ Sundman.ordinary (f t) ∧
      K < ‖pair (deriv f t)‖ ∧ K < ‖sideB (deriv f t)‖ ∧ K < ‖sideC (deriv f t)‖ := by
  have := available g
  obtain ⟨ha,hb⟩ := faster g
  have he := (eventually_gt_atTop T).filter_mono (minima_top (f:=f))
  exact (he.and (at_minima.and (((regular g).filter_mono minima_top).and
    (((unbounded g).eventually (eventually_gt_atTop K)).and
      ((ha.eventually (eventually_gt_atTop K)).and
      (hb.eventually (eventually_gt_atTop K))))))).exists

lemma short :
    ∃ R, ∀ᶠ t in atTop, lengthAt f t ≤ R := by
  let z := g.clock.some
  exact ⟨z.L,z.late.mono (fun t h => (z.tail.short t h).le)⟩

lemma relative_limit : Tendsto (fun t => t⁻¹ • pair (f t)) atTop (𝓝 0) := by
  obtain ⟨b,hb⟩ := short g
  refine squeeze_zero_norm' (a:=fun t : ℝ => b/t) ?_
    (tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (0:ℝ),hb] with t ht hu
  rw [norm_smul_of_nonneg (inv_pos.mpr ht).le,←div_eq_inv_mul]
  exact div_le_div_of_nonneg_right hu ht.le

end Tidal.Passage

end ThreeBody.Space
