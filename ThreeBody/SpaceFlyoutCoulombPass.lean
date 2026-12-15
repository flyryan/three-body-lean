module

public import ThreeBody.SpaceFlyoutCoulombZero

/-! # A spin limit along close approaches gives a sharp distance law -/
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
open Average (minima_top at_minima denominator late_minima length_limit)
variable {l : Filter ℝ}

def AtApproach (f : ℝ → Triple3) (n : ℕ) (U : E) : Prop :=
  ∀ ⦃l : Filter ℝ⦄, l ≤ atTop → Tendsto (lengthAt f) l (𝓝 0) →
    Tendsto (fun t => t^n • BoundedPair.turn f t) l (𝓝 U)

lemma AtApproach.square (h : AtApproach f n U) (hl : l ≤ atTop)
    (hr : Tendsto (lengthAt f) l (𝓝 0)) :
    Tendsto (fun t => t^(2*n) * ‖BoundedPair.turn f t‖^2) l (𝓝 (‖U‖^2)) := by
  apply ((h hl hr).norm.pow 2).congr'
  filter_upwards [(eventually_gt_atTop (0:ℝ)).filter_mono hl] with t ht
  rw [norm_smul_of_nonneg (pow_pos ht n).le,mul_pow,mul_comm 2 n,pow_mul]

lemma AtApproach.minimum (h : AtApproach f n U) (g : Clock M f) :
    Tendsto (fun t => t^(2*n) * lengthAt f t) (minima f) (𝓝 (‖U‖^2/(2*gm M))) := by
  have hk := mul_pos two_pos (gm_pos M)
  have hh := h.square minima_top (length_limit g)
  apply (hh.div (denominator g) hk.ne').congr'
  filter_upwards [g.closest.filter_mono minima_top,at_minima,
    (denominator g).eventually (lt_mem_nhds hk)] with t hh h₁ h₂
  rw [Pi.div_apply,(hh h₁).2.2,div_eq_iff h₂.ne']
  ring

theorem AtApproach.sharp (h : AtApproach f n U) (g : Clock M f) (hn : 0 < n) :
    TightFloor f (fun t => t^(2*n) * lengthAt f t) (‖U‖^2/(2*gm M)) := by
  refine ⟨late_minima g,h.minimum g,patch (P:=fun t =>
      t^(2*n)*‖BoundedPair.turn f t‖^2/(2*gm M)) ?_ ?_⟩
  · filter_upwards [g.spin_floor,eventually_gt_atTop (0:ℝ)] with t ht hp
    rw [div_le_iff₀ (mul_pos two_pos (gm_pos M)),mul_assoc,mul_comm (lengthAt f t)]
    exact mul_le_mul_of_nonneg_left ht (pow_pos hp _).le
  intro l hl he
  have hh : Tendsto (lengthAt f) l (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => (‖U‖^2/(2*gm M))/t^(2*n)) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by omega)).mono_left hl)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
    filter_upwards [he,(eventually_gt_atTop (0:ℝ)).filter_mono hl] with t ht hp
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact ht
  exact (h.square hl hh).div_const _

theorem TightFloor.avoids
    (h : TightFloor f (fun t => t^n * lengthAt f t) a) (ha : 0 < a) :
    ∀ᶠ t in atTop, 0 < lengthAt f t := by
  obtain ⟨p,hp,he⟩ := h.minorant
  filter_upwards [he,hp.eventually (lt_mem_nhds ha),eventually_gt_atTop (0:ℝ)]
    with t ht hh hv
  exact pos_of_mul_pos_right (hh.trans_le ht) (pow_pos hv n).le

end Tidal.LongRange

end ThreeBody.Space
