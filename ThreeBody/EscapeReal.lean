module

public import ThreeBody.EscapeReference

/-! # Scalar comparison rules including an initially tangent barrier -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

variable {a b Y Q h : ℝ → ℝ} {T t u : ℝ}

lemma increasing {f : ℝ → ℝ} (ht : t ≤ u)
    (hd : ∀ r ∈ Icc t u, ∃ d, HasDerivAt f d r ∧ 0 ≤ d) : f t ≤ f u := by
  have hh (r) (hr : r ∈ Icc t u) : DifferentiableAt ℝ f r := by
    obtain ⟨_,h,_⟩ := hd _ hr
    exact h.differentiableAt
  have hm : MonotoneOn f (Icc t u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun r hr =>
      (hh r hr).continuousAt.continuousWithinAt)
    · exact fun r hr => (hh r (interior_subset hr)).differentiableWithinAt
    intro r hr
    obtain ⟨_,h,h'⟩ := hd r (interior_subset hr)
    rwa [h.deriv]
  exact hm (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht

lemma decreasing {f : ℝ → ℝ} (ht : t ≤ u)
    (hd : ∀ r ∈ Icc t u, ∃ d, HasDerivAt f d r ∧ d ≤ 0) : f u ≤ f t := by
  apply neg_le_neg_iff.mp
  apply increasing (f := fun r => -f r) ht
  intro r hr
  obtain ⟨d,h,h'⟩ := hd _ hr
  exact ⟨-d,h.neg,neg_nonneg.mpr h'⟩

lemma preserved {f : ℝ → ℝ} (ht : t ≤ u)
    (hd : ∀ r ∈ Icc t u, HasDerivAt f 0 r) : f u = f t :=
  le_antisymm (decreasing ht fun r hr => ⟨_,hd r hr,le_rfl⟩)
    (increasing ht fun r hr => ⟨_,hd r hr,le_rfl⟩)

lemma rises_right {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt f d t) (hp : 0 < d) :
    ∀ᶠ u in 𝓝[>] t, f t < f u := by
  have hh := hd.tendsto_slope.mono_left (nhdsWithin_mono t
    (show Ioi t ⊆ {t}ᶜ from fun _ h => (show t < _ from h).ne'))
  filter_upwards [hh.eventually (lt_mem_nhds hp),self_mem_nhdsWithin] with u h hu
  change 0 < _root_.slope f t u at h
  rw [slope_def_field] at h
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hu)).mp h)

lemma maintain {f : ℝ → ℝ} {c : ℝ}
    (hc : ContinuousOn f (Icc 0 T)) (hz : c ≤ f 0)
    (hr : ∀ t ∈ Ico 0 T, (∀ u ∈ Icc 0 t, c ≤ f u) → ∀ᶠ u in 𝓝[>] t, c ≤ f u) :
    ∀ t ∈ Icc 0 T, c ≤ f t := by
  have hs := hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := c))
  rw [inter_comm] at hs
  exact fun _ hx => hs.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset hz
    (fun t ht hh => hr t ht (fun _ hu => hh hu)) hx

/-- B' = xP, x ≥ 0. At any prefix where B has stayed above c,
P is nonnegative and has a positive derivative. This also works at P(0)=0. -/
lemma tangent_barrier {B P x : ℝ → ℝ} {c : ℝ}
    (hB : ∀ t ∈ Icc 0 T, HasDerivAt B (x t*P t) t)
    (hx : ∀ t ∈ Icc 0 T, 0 ≤ x t) (hz : c ≤ B 0)
    (hP : ∀ t ∈ Ico 0 T, (∀ u ∈ Icc 0 t, c ≤ B u) →
      0 ≤ P t ∧ ∃ d > 0, HasDerivAt P d t) :
    ∀ t ∈ Icc 0 T, c ≤ B t := by
  apply maintain (fun r hr => (hB r hr).continuousAt.continuousWithinAt) hz
  intro t ht h
  obtain ⟨h₀,d,hd,h'⟩ := hP t ht h
  obtain ⟨v,hv,hv'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (rises_right h' hd)
  filter_upwards [Ioo_mem_nhdsGT ht.2,Ioo_mem_nhdsGT (show t < v from hv)] with u hu huv
  refine (h _ (right_mem_Icc.mpr ht.1)).trans (increasing hu.1.le ?_)
  intro r hr
  have hi : r ∈ Icc 0 T := ⟨ht.1.trans hr.1,hr.2.trans hu.2.le⟩
  refine ⟨_,hB r hi,mul_nonneg (hx _ hi) ?_⟩
  rcases hr.1.eq_or_lt with he|hl
  · rwa [← he]
  exact h₀.trans (show P t < P r from hv' ⟨hl,hr.2.trans_lt huv.2⟩).le

end ThreeBody.Release.Escape
