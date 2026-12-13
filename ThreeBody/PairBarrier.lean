module

public import ThreeBody.PairTurn

/-! # A sign comparison for a projection and a turning momentum -/
@[expose] public section
noncomputable section
open Set Real Filter
open scoped Topology
namespace ThreeBody.Axis
variable {f g u v : ℝ → ℝ} {T t b : ℝ}

/-- If f starts above b and g starts nonnegative, the derivative signs
prevent f from decreasing below its initial value. -/
theorem barrier (cf : ContinuousOn f (Ico 0 T)) (cg : ContinuousOn g (Ico 0 T))
    (df : ∀ t ∈ Ioo 0 T, HasDerivAt f (u t) t)
    (dg : ∀ t ∈ Ioo 0 T, HasDerivAt g (v t) t)
    (hu : ∀ t ∈ Ioo 0 T, 0 ≤ g t → 0 ≤ u t)
    (hv : ∀ t ∈ Ioo 0 T, b < f t → 0 ≤ v t)
    (hf : b < f 0) (hg : 0 ≤ g 0) (ht : t ∈ Ico 0 T) : f 0 ≤ f t := by
  by_contra! hn
  obtain ⟨d,hd,hd'⟩ := exists_between (max_lt hf hn)
  have hc := cf.mono (show Icc 0 t ⊆ Ico 0 T from fun _ h =>
    ⟨h.1,h.2.trans_lt ht.2⟩)
  have hcomp := hc.lowerSemicontinuousOn.isCompact_inter_preimage_Iic isCompact_Icc d
  obtain ⟨s,⟨hs,hs'⟩,hmin⟩ := hcomp.exists_isMinOn (f := id)
    ⟨t,right_mem_Icc.mpr ht.1,(le_max_right b (f t)).trans hd.le⟩ continuousOn_id
  change f s ≤ d at hs'
  have sub : Icc 0 s ⊆ Ico 0 T := fun _ h =>
    ⟨h.1,h.2.trans_lt (hs.2.trans_lt ht.2)⟩
  have sub' : Ioo 0 s ⊆ Ioo 0 T := fun _ h => ⟨h.1,h.2.trans (hs.2.trans_lt ht.2)⟩
  have hm : MonotoneOn g (Icc 0 s) := by
    apply mono_closed (cg.mono sub) (fun t ht => dg t (sub' ht))
    intro x hx
    apply hv x (sub' hx)
    have he : d < f x := by
      apply lt_of_not_ge
      intro hx'
      apply hx.2.not_ge
      exact hmin (show x ∈ Icc 0 t ∩ f ⁻¹' Iic d from
        ⟨⟨hx.1.le,hx.2.le.trans hs.2⟩,hx'⟩)
    exact ((le_max_left b (f t)).trans_lt hd).trans he
  have h₀ := left_mem_Icc.mpr hs.1
  have hm' := mono_closed (cf.mono sub) (fun t ht => df t (sub' ht))
    (fun t ht => hu t (sub' ht) (hg.trans (hm h₀ (Ioo_subset_Icc_self ht) ht.1.le)))
  exact hd'.not_ge ((hm' h₀ (right_mem_Icc.mpr hs.1) hs.1).trans hs')

theorem opposite {c : ℝ}
    (cf : ContinuousOn f (Ico 0 T)) (cg : ContinuousOn g (Ico 0 T))
    (df : ∀ t ∈ Ioo 0 T, HasDerivAt f (u t) t)
    (dg : ∀ t ∈ Ioo 0 T, HasDerivAt g (v t) t)
    (hu : ∀ t ∈ Ioo 0 T, 0 ≤ g t → 0 ≤ u t)
    (hv : ∀ t ∈ Ioo 0 T, b < f t → 0 ≤ v t)
    (hT : 0 < T) (hl : Tendsto f (𝓝[<] T) (𝓝 c)) (hc : c ≤ b)
    (hf : b < f 0) : g 0 < 0 := by
  by_contra! hn
  apply hf.not_ge
  exact (ge_of_tendsto hl (eventually_of_mem (Ico_mem_nhdsLT hT)
    (fun _ ht => barrier cf cg df dg hu hv hf hn ht))).trans hc

end ThreeBody.Axis
