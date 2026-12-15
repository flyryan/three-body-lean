module

public import ThreeBody.SpatialAverageMinima

/-! # A sharp global lower limit attained along every sequence of late minima -/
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
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

open RadialPhase (Clock instant)
variable {m : ℕ}

lemma square_limit (hs : Tendsto (fun t => t^m • BoundedPair.turn f t) atTop (𝓝 U)) :
    Tendsto (fun t => t^(2*m) * ‖BoundedPair.turn f t‖^2) atTop (𝓝 (‖U‖^2)) := by
  apply (hs.norm.pow 2).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [norm_smul_of_nonneg (pow_pos ht m).le,mul_pow,mul_comm 2 m,pow_mul]

lemma pericenter_limit (g : Clock M f)
    (hs : Tendsto (fun t => t^m • BoundedPair.turn f t) atTop (𝓝 U)) :
    Tendsto (fun t => t^(2*m) * lengthAt f t) (minima f) (𝓝 (‖U‖^2/(2*gm M))) := by
  have hk := mul_pos two_pos (gm_pos M)
  have h := (square_limit hs).mono_left (minima_top (f:=f))
  apply (h.div (denominator g) hk.ne').congr'
  filter_upwards [g.closest.filter_mono minima_top,at_minima,
    (denominator g).eventually (lt_mem_nhds hk)] with t hh h₁ h₂
  rw [Pi.div_apply,(hh h₁).2.2,div_eq_iff h₂.ne']
  ring

lemma floor (g : Clock M f)
    (hs : Tendsto (fun t => t^m • BoundedPair.turn f t) atTop (𝓝 U)) :
    liminf (fun t => t^(2*m) * lengthAt f t) atTop = ‖U‖^2/(2*gm M) := by
  have := late_minima g
  have hm := pericenter_limit g hs
  have hb : IsBoundedUnder (· ≥ ·) atTop (fun t => t^(2*m) * lengthAt f t) := by
    apply isBoundedUnder_of_eventually_ge (a:=0)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact mul_nonneg (pow_pos ht _).le (norm_nonneg _)
  have hc := hm.isCoboundedUnder_ge
  have hq : IsCoboundedUnder (· ≥ ·) atTop (fun t => t^(2*m) * lengthAt f t) := by
    obtain ⟨a,ha⟩ := hc
    exact ⟨a,fun b hb => ha b (hb.filter_mono (map_mono minima_top))⟩
  apply le_antisymm
  · exact (liminf_le_liminf_of_le minima_top hb hc).trans_eq hm.liminf_eq
  have h := (square_limit hs).div_const (2*gm M)
  rw [←h.liminf_eq]
  refine liminf_le_liminf ?_ h.isBoundedUnder_ge hq
  filter_upwards [g.spin_floor,eventually_gt_atTop (0:ℝ)] with t ht hp
  rw [div_le_iff₀ (mul_pos two_pos (gm_pos M)),mul_assoc,mul_comm (lengthAt f t)]
  exact mul_le_mul_of_nonneg_left ht (pow_pos hp _).le

end Tidal.Average

end ThreeBody.Space
