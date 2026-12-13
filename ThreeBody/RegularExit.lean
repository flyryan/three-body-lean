module

public import ThreeBody.ContinueTime

/-! # First exit from a positive region in finite time

If continuations have bounded length and endpoints in a compact set
where the differential equation is regular, they extend to a first
zero of the observed function. No maximal-solution assumption is needed.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Release

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : E → E} {z₀ z : ℝ → E} {r T : ℝ} {g : E → ℝ} {P : E → Prop}

structure Extension (F : E → E) (g : E → ℝ) (r : ℝ) (z₀ : ℝ → E)
    (T : ℝ) (z : ℝ → E) : Prop where
  length : r ≤ T
  agrees : EqOn z z₀ (Icc 0 r)
  positive : ∀ u ∈ Icc 0 T, 0 < g (z u)
  motion : ∀ u ∈ Icc 0 T, HasDerivAt z (F (z u)) u

structure Reaches (F : E → E) (g : E → ℝ) (P : E → Prop) (r : ℝ) (z₀ : ℝ → E)
    (T : ℝ) (z : ℝ → E) : Prop where
  length : r < T
  agrees : EqOn z z₀ (Icc 0 r)
  positive : ∀ u ∈ Ico 0 T, 0 < g (z u)
  finish : g (z T) = 0
  ordinary : ∀ u ∈ Icc 0 T, P (z u)
  motion : ∀ u ∈ Icc 0 T, HasDerivAt z (F (z u)) u

lemma past_end (hr : 0 ≤ r) (hg : Continuous g) (ha : ∀ x, 0 < g x → P x)
    (H : Extension F g r z₀ T z) {d : ℝ} (hd : 0 < d)
    {w : ℝ → E} (hw : w 0 = z T)
    (he : ∀ u ∈ Icc 0 d, P (w u) ∧ HasDerivAt w (F (w u)) u) :
    (∃ s y, Reaches F g P r z₀ s y) ∨ ∃ y, Extension F g r z₀ (T+d) y := by
  let y := splice z w T
  have low := hr.trans H.length
  have high : T ≤ T+d := le_add_of_nonneg_right hd.le
  have h₀ : EqOn y z₀ (Icc 0 r) := fun u h =>
    (before z w (h.2.trans H.length)).trans (H.agrees h)
  have hy (u : ℝ) (hu : u ∈ Icc 0 (T+d)) : HasDerivAt y (F (y u)) u :=
    splice_derivative hu hw H.motion (fun s hs => (he s hs).2)
  have hp (u : ℝ) (hu : u ∈ Icc 0 T) : 0 < g (y u) := by
    rw [show y u = z u from before z w hu.2]
    exact H.positive u hu
  have hj (u : ℝ) (hu : u ∈ Icc 0 (T+d)) : P (y u) := by
    rcases le_total u T with h|h
    · exact ha _ (hp _ ⟨hu.1,h⟩)
    rw [show y u = w (u-T) from after hw h]
    exact (he _ ⟨sub_nonneg.mpr h,by linarith only [hu.2]⟩).1
  by_cases h : ∀ u ∈ Icc 0 (T+d), 0 < g (y u)
  · exact Or.inr ⟨y,H.length.trans high,h₀,h,hy⟩
  push Not at h
  obtain ⟨u,hu,hu'⟩ := h
  have hc : ContinuousOn (fun u => g (y u)) (Icc 0 (T+d)) :=
    hg.comp_continuousOn (fun s hs => (hy s hs).continuousAt.continuousWithinAt)
  have hk := hc.lowerSemicontinuousOn.isCompact_inter_preimage_Iic isCompact_Icc 0
  obtain ⟨s,⟨hs,hs'⟩,hm⟩ := hk.exists_isMinOn (f := id) ⟨u,hu,hu'⟩ continuousOn_id
  change g (y s) ≤ 0 at hs'
  have hn : T < s := lt_of_not_ge fun h => hs'.not_gt (hp s ⟨hs.1,h⟩)
  have hb (a : ℝ) (h : a ∈ Ico 0 s) : 0 < g (y a) :=
    lt_of_not_ge fun h' => h.2.not_ge
      (hm (show a ∈ Icc 0 (T+d) ∩ (fun u => g (y u)) ⁻¹' Iic 0 from
        ⟨⟨h.1,h.2.le.trans hs.2⟩,h'⟩))
  have hc' : ContinuousAt (fun a => g (y a)) s := hg.continuousAt.comp (hy s hs).continuousAt
  have hz := ge_of_tendsto (hc'.continuousWithinAt (s := Iio s))
    (eventually_of_mem (Ico_mem_nhdsLT (low.trans_lt hn)) fun _ h => (hb _ h).le)
  exact Or.inl ⟨s,y,H.length.trans_lt hn,h₀,hb,le_antisymm hs' hz,
    fun _ h => hj _ ⟨h.1,h.2.trans hs.2⟩,fun _ h => hy _ ⟨h.1,h.2.trans hs.2⟩⟩

theorem regular_exit [CompleteSpace E] (hr : 0 ≤ r) (hg : Continuous g)
    (ha : ∀ x, 0 < g x → P x) (H : Extension F g r z₀ r z₀)
    {K : Set E} (hk : IsCompact K) {L : ℝ}
    (hb : ∀ T z, Extension F g r z₀ T z → T ≤ L ∧ z T ∈ K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 1 F x)
    (hp : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, P y) :
    ∃ T z, Reaches F g P r z₀ T z := by
  refine bounded_extension hk ⟨r,z₀,H⟩ hb ?_
  intro x hx
  obtain ⟨d,hd,hd'⟩ := flow_near (hf x hx) (hp x hx)
  refine ⟨d,hd,?_⟩
  filter_upwards [hd'] with y hy
  obtain ⟨w,hw,he⟩ := hy
  intro t u hu hu'
  exact past_end hr hg ha hu hd (hw.trans hu'.symm) he

end ThreeBody.Release
