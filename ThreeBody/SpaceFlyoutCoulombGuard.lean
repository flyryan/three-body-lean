module

public import ThreeBody.SpaceFlyoutCoulombApproach

/-! # A sharp lower bound on the full ray from the small-separation expansion -/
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
lemma patch {F P : ℝ → ℝ} (h : ∀ᶠ t in atTop, P t ≤ F t)
    (hl : ∀ l : Filter ℝ, l ≤ atTop → (∀ᶠ t in l, F t ≤ a) → Tendsto P l (𝓝 a)) :
    ∃ p : ℝ → ℝ, Tendsto p atTop (𝓝 a) ∧ ∀ᶠ t in atTop, p t ≤ F t := by
  let l := atTop ⊓ 𝓟 {t | F t ≤ a}
  have hp := hl l inf_le_left
    (eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h))
  refine ⟨fun t => if F t ≤ a then P t else a,?_,?_⟩
  · apply tendsto_def.mpr
    intro s hs
    have hh : ∀ᶠ t in atTop, t ∈ {t | F t ≤ a} → P t ∈ s :=
      eventually_inf_principal.mp (hp.eventually hs)
    filter_upwards [hh] with t ht
    simp only [mem_preimage]
    split
    · exact ht ‹_›
    exact mem_of_mem_nhds hs
  filter_upwards [h] with t ht
  split
  · exact ht
  exact le_of_not_ge ‹_›

lemma small_length {l : Filter ℝ} (hl : l ≤ atTop)
    (he : ∀ᶠ t in l, excess M f W b t ≤ a) :
    Tendsto (lengthAt f) l (𝓝 0) := by
  have hu := (epoch_top M W).mono_left hl
  have hd : Tendsto (fun t => a/epoch M W t) l (𝓝 0) := tendsto_const_nhds.div_atTop hu
  have h₁ := (hd.add_const b).div_atTop ((tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp hu)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h₁
  filter_upwards [he,hu.eventually (eventually_gt_atTop (0:ℝ))] with t ht hp
  simp only [Function.comp_apply]
  rw [le_div_iff₀ (by positivity),mul_comm,←sub_le_iff_le_add,
    le_div_iff₀ hp,mul_comm]
  exact ht

theorem Near.floor (h : Near M f W C A) (g : Clock M f) :
    TightFloor f (excess M f W (‖C‖^2/(2*gm M))) (⟪A,C⟫/gm M) := by
  let u := epoch M W
  let P (t : ℝ) := u t*((u t)^4 * ‖BoundedPair.turn f t‖^2 - ‖C‖^2)/(2*gm M)
  refine ⟨Average.late_minima g,h.minima_limit g,patch (P:=P) ?_ ?_⟩
  · filter_upwards [g.spin_floor,(epoch_top M W).eventually (eventually_gt_atTop (0:ℝ))]
      with t ht hp
    unfold P u excess
    rw [mul_div_assoc,sub_div]
    apply mul_le_mul_of_nonneg_left _ hp.le
    refine sub_le_sub ?_ le_rfl
    rw [div_le_iff₀ (mul_pos two_pos (gm_pos M)),mul_assoc,mul_comm (lengthAt f t)]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  intro l hl he
  have hd := h.next l hl (small_length hl he)
  have hr := (spin_variation (h.first.mono_left hl) hd).div_const (2*gm M)
  rw [mul_div_mul_left _ _ two_ne_zero] at hr
  exact hr

end Tidal.LongRange

end ThreeBody.Space
