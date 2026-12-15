module

public import ThreeBody.SpatialAverageContinuous

/-! # The leading torque on either type of periodic limit -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Average
open Burrau
open Ejection (separation jacobi)
open BoundedPair (turn Outcome lengthAt)
open RadialPhase (Linear Repeats radial profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

variable {X : ℝ → E}

lemma inner_scaled (hx : Repeats f X) :
    Tendsto (fun t => t⁻¹ • pair (f t)) atTop (𝓝 0) := by
  obtain ⟨b,hb⟩ := hx.bounded
  refine squeeze_zero_norm' (a:=fun t : ℝ => t⁻¹*b) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ),hb] with t ht he
    rw [norm_smul_of_nonneg (inv_pos.mpr ht).le]
    exact mul_le_mul_of_nonneg_left he (inv_pos.mpr ht).le
  simpa only [zero_mul] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).mul_const b

lemma scaled_vectors (hx : Repeats f X)
    (hW : Tendsto (fun t => t⁻¹ • jacobi M f t) atTop (𝓝 W)) :
    Tendsto (fun t => t⁻¹ • ((f t).2.1-(f t).1)) atTop (𝓝 (-W)) ∧
    Tendsto (fun t => t⁻¹ • ((f t).2.2-(f t).1)) atTop (𝓝 (-W)) := by
  have hb : Tendsto (fun t => t⁻¹ • ((f t).2.1-(f t).1)) atTop (𝓝 (-W)) := by
    have hh := hW.neg.sub ((inner_scaled hx).const_smul (Flyout.right M))
    rw [smul_zero,sub_zero] at hh
    apply hh.congr'
    filter_upwards with t
    unfold jacobi Flyout.offset
    module
  refine ⟨hb,?_⟩
  have hh := hb.add (inner_scaled hx)
  rw [add_zero] at hh
  apply hh.congr'
  filter_upwards with t
  unfold pair
  module

lemma apart (h : Outcome D f) :
    ∀ᶠ t in atTop, t ∈ D ∧ 0 < separation (f t) := by
  obtain ⟨⟨T,c,hc,hd,hs⟩,_⟩ := h
  filter_upwards [eventually_ge_atTop T,eventually_gt_atTop (0:ℝ)] with t ht hp
  exact ⟨hd ht,(mul_pos hc hp).trans_le (hs t ht)⟩

theorem expansion (H : Flight M e D f) (h : Outcome D f) (hx : Repeats f X)
    (hw : 0 < ‖W‖) (hW : Tendsto (fun t => t⁻¹ • jacobi M f t) atTop (𝓝 W)) :
    Tendsto (fun t => t^3 • deriv (BoundedPair.turn f) t - leading M W (X t)) atTop (𝓝 0) := by
  obtain ⟨hv,hh⟩ := scaled_vectors hx hW
  apply (substitute M hw hx hv hh).congr'
  filter_upwards [apart h,eventually_gt_atTop (0:ℝ)] with t ht hp
  obtain ⟨ha,hb⟩ := lt_min_iff.mp ht.2
  rw [scaled M _ hp ha hb,(BoundedPair.turn_rate H ht.1 ht.2).deriv,measured M ht.2]

end Tidal.Average

end ThreeBody.Space
