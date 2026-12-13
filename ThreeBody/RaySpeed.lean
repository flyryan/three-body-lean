module

public import ThreeBody.RayEnergy

/-! # One fall is strictly faster at every common interior ratio -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Cut
open ThreeBody.Uniform
variable {M : Masses} {x y a b c h r p v k T S t u : ℝ}

variable {P Q : Track}

namespace Match
variable (D : Match M h T S P Q)

lemma no_first_zero {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 T)) (h0 : 0 < f 0)
    (hd : ∀ u ∈ Ioo 0 T, f u = 0 → ∃ d, HasDerivAt f d u ∧ 0 < d)
    (ht : t ∈ Ico 0 T) : 0 < f t := by
  by_contra! hn
  have hC := hc.mono (Icc_subset_Icc_right ht.2.le)
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc' ht.1 hC (show 0 ∈ Icc (f t) (f 0) from ⟨hn,h0.le⟩)
  let zeros := {u : ℝ | u ∈ Icc 0 t ∧ f u = 0}
  have hk : IsCompact zeros := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq hC continuousOn_const) (fun _ h => h.1)
  obtain ⟨u,⟨hu,hu0⟩,hm⟩ := hk.exists_isMinOn ⟨v,hv,he⟩ continuousOn_id
  have hp : 0 < u := hu.1.lt_of_ne (fun h => h0.ne (h ▸ hu0.symm))
  obtain ⟨d,hd,h₁⟩ := hd u ⟨hp,hu.2.trans_lt ht.2⟩ hu0
  apply h₁.not_ge
  apply le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsLT_le_nhdsNE u))
  filter_upwards [Ioo_mem_nhdsLT hp] with a ha
  rw [slope_def_field,hu0,sub_zero]
  apply div_nonpos_of_nonneg_of_nonpos _ (sub_nonpos.mpr ha.2.le)
  by_contra! h
  have ha' := ha.2.le.trans hu.2
  obtain ⟨b,hb,hb'⟩ := intermediate_value_Icc' ha.1.le
    (hC.mono (Icc_subset_Icc_right ha')) (show 0 ∈ Icc (f a) (f 0) from ⟨h.le,h0.le⟩)
  exact (hb.2.trans_lt ha.2).not_ge (hm (a := b) ⟨⟨hb.1,hb.2.trans ha'⟩,hb'⟩)

lemma synced_deriv {f : ℝ → ℝ} (ht : t ∈ Ioo 0 S)
    (hd : HasDerivAt f (P.rate (D.sync t) * a) (D.sync t)) :
    HasDerivAt (fun u => f (D.sync u)) (Q.rate t * (Q.p t/P.p (D.sync t)) * a) t := by
  have hu := Ioo_subset_Icc_self ht
  have hr := D.first.tick _ (D.domain _ hu)
  have hp := D.speed hu
  convert! hd.comp t (D.derivative ht) using 1
  field_simp

lemma speed_order (ht : t ∈ Ico 0 S) : Q.p t < P.p (D.sync t) := by
  let f (u) := P.p (D.sync u)-Q.p u
  have hx : ContinuousOn f (Icc 0 S) :=
    (D.first.pc.comp D.continuous (fun _ h => D.domain _ h)).sub D.second.pc
  have hp : 0 < f 0 := sub_pos.mpr (D.second.rest.trans_lt (D.speed D.second.start))
  rw [← sub_pos]
  refine no_first_zero (f := f) hx hp ?_ ht
  intro u hu h
  have h₁ := Ioo_subset_Icc_self hu
  have hi : P.p (D.sync u) = Q.p u := sub_eq_zero.mp h
  have hh := D.synced_deriv hu (D.first.dp _ (D.domain _ h₁))
  refine ⟨_,hh.sub (D.second.dp u h₁),?_⟩
  have hv := D.radial_order h₁ hi
  have he := D.second.p_positive D.other (Ioo_subset_Ioc_self hu)
  rw [D.same u h₁,hi,div_self he.ne']
  linarith only [mul_pos (D.second.tick _ h₁) (mul_pos (sub_pos.mpr hv) he)]

end Match

end ThreeBody.Release.Cut
