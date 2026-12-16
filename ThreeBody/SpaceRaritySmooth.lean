module

public import ThreeBody.SpaceRarityArc

/-! # Continuity and differentiability on the mass curve -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Set Filter
open scoped Topology
variable {k t a b : ℝ}

lemma Zone.intermediate (ha : Zone k a) (hb : Zone k b) (ht : t∈Icc a b) : Zone k t :=
  ⟨ha.curve,ha.lower.trans ht.1,ht.2.trans hb.upper,
    (mul_le_mul_of_nonneg_left ht.2 (zero_lt_one.trans hb.curve).le).trans hb.tilt⟩

lemma Zone.near (ha : Zone k a) (hb : Zone k b) (ht : t∈Ioo a b) :
    ∀ᶠ s in 𝓝 t, Zone k s :=
  (show ∀ᶠ s in 𝓝 t, s∈Icc a b from Icc_mem_nhds ht.1 ht.2).mono (fun _ hs => ha.intermediate hb hs)

lemma Zone.along_diff (h : Zone k t) (a : ℝ) :
    DifferentiableAt ℝ (fun s => along k s a) t := by
  have hn := h.denom.ne'
  unfold along scale press shareAt share
  unfold den at hn ⊢
  fun_prop (disch:=assumption)

lemma Zone.stays (h : Zone k t) : ∀ᶠ s in 𝓝 t, Positive k s (axis k t) := by
  have hn := h.denom.ne'
  have hc : ContinuousAt (fun s => pressAt k s (axis k t)) t := by
    unfold pressAt press shareAt share
    unfold den at hn ⊢
    fun_prop (disch:=assumption)
  exact (continuousAt_const.eventually_lt hc h.root.press).mono
    (fun _ hs => ⟨h.root.mean,hs⟩)

/-- A lower secant bound gives continuity even on the closed ends. -/
lemma axis_cont (k : ℝ) : ContinuousOn (axis k) {t | Zone k t} := by
  intro t ht
  have h : Zone k t := ht
  have hf : ContinuousAt (factor k) t := by unfold factor; fun_prop
  have hg : ContinuousAt (fun s => |along k s (axis k t)|/factor k s) t :=
    (h.along_diff _).continuousAt.abs.div hf h.branch.ne'
  have hu : Tendsto (fun s => |along k s (axis k t)|/factor k s) (𝓝 t) (𝓝 0) := by
    simpa only [ContinuousAt,h.root.eq,abs_zero,zero_div] using hg
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
    (hu.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin,h.stays.filter_mono nhdsWithin_le_nhds] with s hs hp
  have j : Zone k s := hs
  have hh := gap_lower j j.root.toPositive hp
  rw [Real.norm_eq_abs,le_div_iff₀ j.branch]
  have he := congrArg abs (along_sub j (axis k s) (axis k t))
  rw [j.root.eq,zero_sub,abs_neg,abs_mul,abs_of_pos (j.branch.trans hh)] at he
  rw [he]
  exact mul_le_mul_of_nonneg_left hh.le (abs_nonneg _)

lemma gap_cont (h : Zone k t) (hc : ContinuousAt (axis k) t) :
    ContinuousAt (fun s => gap k s (axis k s) a) t := by
  have hn := h.denom.ne'
  unfold gap factor charge pressAt press shareAt slope share skew
  unfold den at hn ⊢
  fun_prop (disch:=assumption)

/-- A direct difference quotient avoids choosing branches of a radical. -/
theorem axis_diff (h : Zone k t) (he : ∀ᶠ s in 𝓝 t, Zone k s) :
    DifferentiableAt ℝ (axis k) t := by
  let g := fun s => along k s (axis k t)
  let b := fun s => gap k s (axis k s) (axis k t)
  have hc : ContinuousAt (axis k) t := (axis_cont k).continuousAt he
  have hd : ContinuousAt b t := gap_cont h hc
  have hp : 0<b t := h.branch.trans
    (gap_lower h h.root.toPositive h.root.toPositive)
  have ha : HasDerivAt g (deriv g t) t := (h.along_diff _).hasDerivAt
  have hq := (hasDerivAt_iff_tendsto_slope.mp ha).neg.div
    (hd.tendsto.mono_left nhdsWithin_le_nhds) hp.ne'
  apply HasDerivAt.differentiableAt (f':=-deriv g t/b t)
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine hq.congr' ?_
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,
    h.stays.filter_mono nhdsWithin_le_nhds] with s hs ho
  have hn : b s≠0 := (hs.branch.trans (gap_lower hs hs.root.toPositive ho)).ne'
  change -_ / b s = _
  rw [slope_def_field,slope_def_field]
  have hu : -g s=(axis k s-axis k t)*b s := by
    simpa only [hs.root.eq,zero_sub] using along_sub hs (axis k s) (axis k t)
  have hz : g t=0 := h.root.eq
  rw [hz,sub_zero,←neg_div,hu,div_right_comm,mul_div_cancel_right₀ _ hn]

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
