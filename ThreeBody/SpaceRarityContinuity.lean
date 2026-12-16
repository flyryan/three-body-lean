module

public import ThreeBody.SpaceRarityPath

/-! # Joint continuity and regularity wherever positive pressure is possible -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Set Filter
open scoped Topology

section
variable {X : Type} [TopologicalSpace X] {s : Set X} {k t : X → ℝ}

/-- Joint continuity, including the edges of the permitted parameter set. -/
lemma track_on (hk : ContinuousOn k s) (ht : ContinuousOn t s)
    (hz : ∀ i∈s, Domain (k i) (t i)) :
    ContinuousOn (fun i => track (k i) (t i)) s := by
  intro i hi
  have h := hz i hi
  let a := track (k i) (t i)
  have hn := h.denom.ne'
  have hc := hk i hi
  have hd := ht i hi
  have hf : ContinuousWithinAt (fun j => factor (k j) (t j)) s i := by
    unfold factor
    fun_prop
  have hg : ContinuousWithinAt (fun j => shareAt (k j) (t j) a) s i := by
    refine ContinuousWithinAt.div (f:=fun j => (525*(k j*t j)-125)*a-225*(k j*t j)+75)
      (g:=fun j => den (t j) (k j*t j)) ?_ ?_ hn
    · fun_prop
    unfold den
    fun_prop
  have hu : ContinuousWithinAt (fun j => pressAt (k j) (t j) a) s i := by
    unfold pressAt press
    fun_prop
  have hv : ContinuousWithinAt (fun j => along (k j) (t j) a) s i := by
    unfold along scale press
    fun_prop
  have hs : ∀ᶠ j in 𝓝[s] i, Positive (k j) (t j) a :=
    ((hu.eventually (lt_mem_nhds h.root.press))).mono
      (fun _ h₁ => ⟨h.root.mean,h₁⟩)
  have hn₁ : Tendsto (fun j => |along (k j) (t j) a|/factor (k j) (t j)) (𝓝[s] i) (𝓝 0) := by
    have hx := hv.abs.div hf h.branch.ne'
    simpa only [ContinuousWithinAt,Pi.div_apply,a,h.root.eq,abs_zero,zero_div] using! hx
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hn₁
  filter_upwards [self_mem_nhdsWithin,hs] with j hj hp
  have f := hz j hj
  have hh := f.lower_gap f.root.toPositive hp
  rw [Real.norm_eq_abs,le_div_iff₀ f.branch]
  have he := congrArg abs (f.along_sub (track (k j) (t j)) a)
  rw [f.root.eq,zero_sub,abs_neg,abs_mul,abs_of_pos (f.branch.trans hh)] at he
  rw [he]
  exact mul_le_mul_of_nonneg_left hh.le (abs_nonneg _)

lemma gapRate_on (hk : ContinuousOn k s) (ht : ContinuousOn t s)
    (hz : ∀ i∈s, Domain (k i) (t i)) :
    ContinuousOn (fun i => gapRate (k i) (t i)) s := by
  have ha := track_on hk ht hz
  have hb : ∀ i∈s, den (t i) (k i*t i)≠0 := fun i hi => (hz i hi).denom.ne'
  unfold gapRate shareAt share den
  unfold den at hb
  fun_prop (disch:=assumption)

lemma pressure_on (hk : ContinuousOn k s) (ht : ContinuousOn t s)
    (hz : ∀ i∈s, Domain (k i) (t i)) :
    ContinuousOn (fun i => pressureAt (k i) (t i)) s := by
  have ha := track_on hk ht hz
  have hn := gapRate_on hk ht hz
  change ContinuousOn (fun i => press (track (k i) (t i)) (gapRate (k i) (t i)) (t i)) s
  unfold press
  fun_prop

end

variable {k t a : ℝ}

lemma track_cont (k : ℝ) : ContinuousOn (track k) {t | Domain k t} :=
  track_on (k:=fun _ => k) (t:=fun t => t) continuousOn_const continuousOn_id (fun _ h => h)

lemma Domain.along_diff (h : Domain k t) (a : ℝ) :
    DifferentiableAt ℝ (fun s => along k s a) t := by
  have hn := h.denom.ne'
  unfold along scale press shareAt share
  unfold den at hn ⊢
  fun_prop (disch:=assumption)

lemma Domain.stays (h : Domain k t) : ∀ᶠ s in 𝓝 t, Positive k s (track k t) := by
  have hn := h.denom.ne'
  have hc : ContinuousAt (fun s => pressAt k s (track k t)) t := by
    unfold pressAt press shareAt share
    unfold den at hn ⊢
    fun_prop (disch:=assumption)
  exact (continuousAt_const.eventually_lt hc h.root.press).mono
    (fun _ hs => ⟨h.root.mean,hs⟩)

lemma track_gap_cont (h : Domain k t) (hc : ContinuousAt (track k) t) :
    ContinuousAt (fun s => gap k s (track k s) a) t := by
  have hn := h.denom.ne'
  unfold gap factor charge pressAt press shareAt slope share skew
  unfold den at hn ⊢
  fun_prop (disch:=assumption)

/-- A direct difference quotient avoids choosing branches of a radical. -/
theorem track_diff (h : Domain k t) (he : ∀ᶠ s in 𝓝 t, Domain k s) :
    DifferentiableAt ℝ (track k) t := by
  let g := fun s => along k s (track k t)
  let b := fun s => gap k s (track k s) (track k t)
  have hc : ContinuousAt (track k) t := (track_cont k).continuousAt he
  have hd : ContinuousAt b t := track_gap_cont h hc
  have hp : 0<b t := h.branch.trans
    (h.lower_gap h.root.toPositive h.root.toPositive)
  have ha : HasDerivAt g (deriv g t) t := (h.along_diff _).hasDerivAt
  have hq := (hasDerivAt_iff_tendsto_slope.mp ha).neg.div
    (hd.tendsto.mono_left nhdsWithin_le_nhds) hp.ne'
  apply HasDerivAt.differentiableAt (f':=-deriv g t/b t)
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine hq.congr' ?_
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,
    h.stays.filter_mono nhdsWithin_le_nhds] with s hs ho
  have hn : b s≠0 := (hs.branch.trans (hs.lower_gap hs.root.toPositive ho)).ne'
  change -_ / b s = _
  rw [slope_def_field,slope_def_field]
  have hu : -g s=(track k s-track k t)*b s := by
    simpa only [hs.root.eq,zero_sub] using hs.along_sub (track k s) (track k t)
  have hz : g t=0 := h.root.eq
  rw [hz,sub_zero,←neg_div,hu,div_right_comm,mul_div_cancel_right₀ _ hn]

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
