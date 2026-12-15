module

public import ThreeBody.SpaceFlyoutCoulombChannel

/-! # Controlling the energy assigned to a possibly colliding pair -/
@[expose] public section
noncomputable section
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
open RadialPhase (instant outside)
open Flyout (innerMass outerMass inner_pos outer_pos left right left_pos right_pos)
open Detection (positive_gravity dilation radial effect)
open Ejection (Ejected)
variable {h u : ℝ}

namespace Channel
variable (j : Channel M e D f)

def tax := (left M + right M) / j.c

def cost := outerMass M * (Detection.gravity M*j.tax +
  Detection.gravity M/j.c^2 * (2*‖j.W‖ + 1)/2)/innerMass M

lemma cost_pos : 0 < j.cost := by
  have := positive_gravity M
  have := outer_pos M
  have := inner_pos M
  have := left_pos M
  have := right_pos M
  have := j.hc
  unfold cost tax
  positivity

lemma tax_bound (ht : j.T ≤ t) :
    |outside M (f t)| ≤ j.tax / t := by
  have h := mul_pos j.hc (j.pos ht)
  have hl := left_pos M
  have hr := right_pos M
  obtain ⟨ha,hb⟩ := le_min_iff.mp (j.sep t ht)
  unfold outside tax
  rw [abs_of_nonneg (by positivity),div_div,add_div]
  exact add_le_add (div_le_div_of_nonneg_left hl.le h ha)
    (div_le_div_of_nonneg_left hr.le h hb)

lemma speed_cost : ∀ᶠ t in atTop,
    |‖j.W‖^2-‖deriv (jacobi M f) t‖^2| ≤
      Detection.gravity M / j.c^2 / t * (2*‖j.W‖ + 1) := by
  filter_upwards [j.late,j.velocity.norm.eventually
    (gt_mem_nhds (lt_add_one ‖j.W‖))] with t ht hw
  rw [sq_sub_sq,mul_comm (‖j.W‖ + _),abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul ((abs_norm_sub_norm_le _ _).trans (j.error t ht))
    (by linarith only [hw]) (by positivity) ((norm_nonneg _).trans (j.error t ht))

lemma energy_cost : ∀ᶠ t in atTop, |instant M e f t-j.limit| ≤ j.cost/t := by
  filter_upwards [j.late,j.speed_cost] with t ht hv
  have he : instant M e f t - j.limit =
      outerMass M * (Detection.gravity M*outside M (f t) +
        (‖j.W‖^2-‖deriv (jacobi M f) t‖^2)/2)/innerMass M := by
    unfold instant limit
    ring
  rw [he,abs_div,abs_mul,abs_of_pos (outer_pos M),abs_of_pos (inner_pos M)]
  calc
    _ ≤ outerMass M * (Detection.gravity M*(j.tax/t) +
        (Detection.gravity M/j.c^2/t*(2*‖j.W‖ + 1))/2)/innerMass M := by
      apply div_le_div_of_nonneg_right _ (inner_pos M).le
      apply mul_le_mul_of_nonneg_left _ (outer_pos M).le
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_pos (positive_gravity M),abs_div,abs_of_pos (show (0:ℝ) < 2 from two_pos)]
      exact add_le_add (mul_le_mul_of_nonneg_left (j.tax_bound ht) (positive_gravity M).le)
        (div_le_div_of_nonneg_right hv two_pos.le)
    _ = _ := by unfold cost; ring

lemma energy : Tendsto (instant M e f) atTop (𝓝 j.limit) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (by simpa only [Real.norm_eq_abs,id_eq] using j.energy_cost)
    (tendsto_const_nhds.div_atTop tendsto_id)

end Channel

end Tidal.LongRange

end ThreeBody.Space
