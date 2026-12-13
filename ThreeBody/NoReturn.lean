module

public import ThreeBody.TieRate

/-! # Excluding a return to equal arms after a change of order -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Release
open Axis ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {T t r : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E}

lemma first_upcrossing {f : ℝ → ℝ} (hr : r < t) (hn : f r < 0) (hp : 0 ≤ f t)
    (hf : ContinuousOn f (Icc r t)) :
    ∃ s ∈ Ioc r t, f s = 0 ∧ (∀ u ∈ Ico r s, f u < 0) ∧
      ∀ d, HasDerivAt f d s → 0 ≤ d := by
  have hk := hf.upperSemicontinuousOn.isCompact_inter_preimage_Ici isCompact_Icc 0
  obtain ⟨s,⟨hs,hs'⟩,hm⟩ := hk.exists_isMinOn (f := id)
    ⟨t,right_mem_Icc.mpr hr.le,hp⟩ continuousOn_id
  change 0 ≤ f s at hs'
  have h : r < s := hs.1.lt_of_ne (fun he => by rw [← he] at hs';exact hn.not_ge hs')
  have hb (u : ℝ) (hu : u ∈ Ico r s) : f u < 0 := by
    by_contra! hz
    exact hu.2.not_ge (hm (show u ∈ Icc r t ∩ f ⁻¹' Ici 0 from
      ⟨⟨hu.1,hu.2.le.trans hs.2⟩,hz⟩))
  have hw := (hf s hs).mono (show Ico r s ⊆ Icc r t from fun _ hu =>
    ⟨hu.1,hu.2.le.trans hs.2⟩)
  have hz : f s = 0 := le_antisymm (le_of_tendsto
    (hw.mono_of_mem_nhdsWithin (Ico_mem_nhdsLT h))
    (eventually_of_mem (Ico_mem_nhdsLT h) fun _ hu => (hb _ hu).le)) hs'
  refine ⟨s,⟨h,hs.2⟩,hz,hb,?_⟩
  intro d hd
  apply ge_of_tendsto (hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE s))
  filter_upwards [Ico_mem_nhdsLT h] with u hu
  rw [slope_def_field,hz,sub_zero]
  exact (div_pos_of_neg_of_neg (hb u hu) (sub_neg.mpr hu.2)).le

/-- The initial projection of body 2 onto side 1-3 lies beyond that
pair's center of mass toward body 3, which is at least as heavy as 1.
This protects the comparison between sides 2-3 and 1-2. -/
def Guard (M : Masses) (Q : Bodies E) :=
  M.m₁ ≤ M.m₃ ∧ M.m₂ ≤ M.m₃ ∧
    (M.m₃-M.m₁)*d13 Q < (M.m₁+M.m₃)*(d12 Q-d23 Q)

theorem Drop.guarded (H : Drop M T q v) (h : Guard M (q 0)) (ht : t ∈ Icc 0 T) :
    d23 (q t) < d12 (q t) := by
  have hh := H.cycle.reverse.keep_order (t := t) h.1
  simp only [Relabel.reverse,Relabel.next,Relabel.cycle,Relabel.flip,gap,d23,d12,d13,
    norm_sub_rev (q 0).1 (q 0).2.1,norm_sub_rev (q t).1 (q t).2.1] at hh
  exact sub_pos.mp (hh h.2.2 ht)

def Committed (M : Masses) (Q V : Bodies E) :=
  gap Q < 0 ∧ 0 ≤ imbalance M Q V ∧ impulse M Q V ≤ 0

theorem Drop.no_return (H : Drop M T q v) (hg : Guard M (q 0)) (hr : r ∈ Icc 0 T)
    (hc : Committed M (q r) (v r)) (ht : t ∈ Icc r T) : gap (q t) < 0 := by
  rcases ht.1.eq_or_lt with h|h
  · rw [← h]; exact hc.1
  by_contra! hw
  have hf : ContinuousOn (fun u => gap (q u)) (Icc r t) := fun u hu =>
    (H.gap_deriv ⟨hr.1.trans hu.1,hu.2.trans ht.2⟩).continuousAt.continuousWithinAt
  obtain ⟨s,hs,he,hb,hd⟩ := first_upcrossing h hc.1 hw hf
  have hs' : s ∈ Icc 0 T := ⟨hr.1.trans hs.1.le,hs.2.trans ht.2⟩
  have hh := H.moves hg.1 hr.1 hs'.2 hs.1
    (fun u hu => H.guarded hg ⟨hr.1.trans hu.1.le,hu.2.le.trans hs'.2⟩)
    (fun u hu => hb u (Ioo_subset_Ico_self hu))
  exact (H.inward_tie hs' hg.2.1 he (H.guarded hg hs') (hc.2.1.trans_lt hh.1)
    (hh.2.trans_le hc.2.2)).not_ge (hd _ (H.gap_deriv hs'))

end ThreeBody.Release
