module

public import ThreeBody.RadialBound
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Comparing functions in a reversed collision parameter

The parameter increases from total collision toward the prescribed
initial point. Ordinary times immediately to the right in physical time
give ordinary parameter values immediately to the left. No assumption
about a finite number of earlier binary encounters is added.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Sundman
variable {a b T : ℝ} {f t : ℝ → ℝ} {good : ℝ → Prop}

/-- Monotonicity on a closed interval after any continuous decreasing
change of parameter that is injective there. -/
theorem Pieces.reverse_compare (H : Pieces T good) (hab : a ≤ b)
    (tc : ContinuousOn t (Icc a b)) (ts : StrictAntiOn t (Icc a b))
    (ht : ∀ u ∈ Ioc a b, t u ∈ Ico 0 T) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ u ∈ Ioo a b, good (t u) → ∃ d ≥ 0, HasDerivAt f d u) :
    f a ≤ f b := by
  by_cases he : a = b
  · exact he ▸ le_rfl
  have hp : 0 < b-a := sub_pos.mpr (hab.lt_of_ne he)
  let r := fun x : ℝ => b-x
  have hr : MapsTo r (Icc 0 (b-a)) (Icc a b) := by
    rintro x ⟨hx,hx'⟩
    unfold r
    constructor <;> linarith
  have hx : Pieces (b-a) (fun x => good (t (r x))) := by
    intro x h
    have h' := hr (Ico_subset_Icc_self h)
    have ha : r x ∈ Ioc a b :=
      ⟨by unfold r; linarith only [h.2],h'.2⟩
    obtain ⟨y,hy,hh⟩ := H _ (ht _ ha)
    have hc' := (tc.comp (continuousOn_const.sub continuousOn_id) hr) x (Ico_subset_Icc_self h)
    have hm : ∀ᶠ z in 𝓝[>] x, z ∈ Icc 0 (b-a) :=
      mem_of_superset (Ioo_mem_nhdsGT h.2) fun _ hz => ⟨h.1.trans hz.1.le,hz.2.le⟩
    have hl : ∀ᶠ z in 𝓝[>] x, t (r z) < y :=
      (hc'.mono_left (nhdsWithin_le_of_mem hm)).eventually (gt_mem_nhds hy)
    obtain ⟨s,hs,hs'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hm.and hl)
    refine ⟨s,hs,fun z hz => ?_⟩
    obtain ⟨hz',hz''⟩ := hs' hz
    exact hh _ ⟨ts (hr hz') h' (sub_lt_sub_left hz.1 b),hz''⟩
  have hs : -(f (r 0)) ≤ -(f (r (b-a))) := by
    apply hx.compare le_rfl le_rfl hp.le
      ((hc.comp (continuousOn_const.sub continuousOn_id) hr).neg)
    intro x h hg
    have hm : r x ∈ Ioo a b := by
      unfold r
      constructor <;> linarith only [h.1,h.2]
    obtain ⟨d,hd',hf⟩ := hd _ hm hg
    have hd₀ : HasDerivAt r (0-1) x := (hasDerivAt_const _ b).sub (hasDerivAt_id' _)
    exact ⟨_,by linarith only [hd'],(hf.comp x hd₀).neg⟩
  simpa [r] using hs

end ThreeBody.Sundman
