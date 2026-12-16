module

public import ThreeBody.SpaceRarityJoint

/-! # Differentiation in the shape of the lighter pair -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Set Filter
open scoped Topology

structure Lateral (k t : ℝ) : Prop extends Zone k t where
  stays : ∀ᶠ s in 𝓝 k, Zone s t

variable {k t : ℝ}

namespace Lateral

lemma pos_k (h : Lateral k t) : 0<k := zero_lt_one.trans h.curve

lemma full_axis (h : Lateral k t) : ContinuousAt (fun s => axis s t) k :=
  (axis_on (k:=fun i : ℝ => i) (t:=fun _ => t) (s:={x | Zone x t})
    continuousOn_id continuousOn_const (fun _ j => j)).continuousAt h.stays

lemma fixed_axis (h : Lateral k t) : ∀ᶠ s in 𝓝 k, Positive s t (axis k t) := by
  have hn := h.denom.ne'
  have hc : ContinuousAt (fun s => pressAt s t (axis k t)) k := by
    unfold pressAt press shareAt share
    unfold den at hn ⊢
    fun_prop (disch:=assumption)
  exact (continuousAt_const.eventually_lt hc h.root.press).mono
    (fun _ hs => ⟨h.root.mean,hs⟩)

/-- Differentiate the same secant identity in the split at fixed t. -/
lemma differentiable (h : Lateral k t) : DifferentiableAt ℝ (fun s => axis s t) k := by
  let g := fun s => along s t (axis k t)
  let b := fun s => gap s t (axis s t) (axis k t)
  have hn := h.denom.ne'
  have hd : ContinuousAt b k := by
    have hc := h.full_axis
    unfold b gap factor charge pressAt press shareAt slope share skew
    unfold den at hn ⊢
    fun_prop (disch:=assumption)
  have hp : 0<b k := h.branch.trans (gap_lower h.toZone h.root.toPositive h.root.toPositive)
  have hf : DifferentiableAt ℝ g k := by
    unfold g along scale press shareAt share
    unfold den at hn ⊢
    fun_prop (disch:=assumption)
  have hq := (hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt).neg.div
    (hd.tendsto.mono_left nhdsWithin_le_nhds) hp.ne'
  apply HasDerivAt.differentiableAt (f':=-deriv g k/b k)
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine hq.congr' ?_
  filter_upwards [h.stays.filter_mono nhdsWithin_le_nhds,
    h.fixed_axis.filter_mono nhdsWithin_le_nhds] with s hs ho
  have hu : b s≠0 := (hs.branch.trans (gap_lower hs hs.root.toPositive ho)).ne'
  change -_ / b s = _
  rw [slope_def_field,slope_def_field]
  have he : -g s=(axis s t-axis k t)*b s := by
    simpa only [hs.root.eq,zero_sub] using along_sub hs (axis s t) (axis k t)
  have hz : g k=0 := h.root.eq
  rw [hz,sub_zero,←neg_div,he,div_right_comm,mul_div_cancel_right₀ _ hu]

end Lateral
end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
