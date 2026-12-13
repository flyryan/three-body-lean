module

public import ThreeBody.VelocityDeadline

/-! # Equality in the velocity clock forces the optimal shape -/
@[expose] public section
noncomputable section
open Set Real Filter
open scoped Topology
namespace ThreeBody.Sundman.Arc

variable {C : Arc} {I W K : ℝ → ℝ} {T e t : ℝ} {good : ℝ → Prop}
variable (H : Approach T e good I W K)
variable (he : C.e = e)
variable (hk : ∀ a ∈ Ioo 0 T, good a → C.k ≤ (K a/2-e)*√(I a))
variable (hs : ∀ a ∈ Ioo 0 T, good a → (W a+e*a)^2 ≤ I a*K a)
include H he hk hs

theorem exact_inside (hz : T ≤ C.estimate e I W 0)
    (ht : t ∈ Ioo 0 T) (hg : good t) :
    (W t+e*t)^2 = I t*K t ∧ (K t/2-e)*√(I t) = C.k := by
  have hh : HasDerivAt (C.estimate e I W) 0 t := by
    apply (hasDerivAt_const t T).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    have hm := estimate_mono H he.le hk hs (left_mem_Ico.mpr H.time)
      (Ioo_subset_Ico_self hu) hu.1.le
    exact le_antisymm (estimate_le H he.le hk hs (Ioo_subset_Ico_self hu)) (hz.trans hm)
  have hd := (estimate_deriv H C ht hg).unique hh
  have hi := H.positive _ (Ioo_subset_Ico_self ht)
  have hp := sqrt_pos.mpr hi
  obtain ⟨ha,hb⟩ := (C.change_nonneg (w := -(W t+e*t)/√(I t)) (L := K t/2+e) hp
    (by rw [div_pow,neg_sq,sq_sqrt hi.le,div_le_iff₀ hi]
        unfold Arc.e at he
        linarith only [hs t ht hg,congrArg (fun z => z*I t) he])
    (by unfold Arc.e at he
        linarith only [hk t ht hg,congrArg (fun z => z*√(I t)) he])).2 hd
  rw [div_pow,neg_sq,sq_sqrt hi.le,div_eq_iff hi.ne'] at ha
  unfold Arc.e at he
  exact ⟨by linarith only [ha,congrArg (fun z => z*I t) he],
    by linarith only [hb,congrArg (fun z => z*√(I t)) he]⟩

theorem exact_start (hz : T ≤ C.estimate e I W 0)
    (hc : Tendsto K (𝓝[>] 0) (𝓝 (K 0))) :
    (W 0)^2 = I 0*K 0 ∧ (K 0/2-e)*√(I 0) = C.k := by
  have ho : Ico 0 T ∈ 𝓝[>] (0:ℝ) :=
    mem_of_superset (Ioo_mem_nhdsGT H.time) Ioo_subset_Ico_self
  have hi : Tendsto I (𝓝[>] 0) (𝓝 (I 0)) :=
    (H.size 0 (left_mem_Icc.mpr H.time.le)).mono_left
      (nhdsWithin_le_of_mem (mem_of_superset ho Ico_subset_Icc_self))
  have hw : Tendsto W (𝓝[>] 0) (𝓝 (W 0)) :=
    (H.rate 0 (left_mem_Ico.mpr H.time)).mono_left (nhdsWithin_le_of_mem ho)
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hd := (hw.add (ht.const_mul e)).pow 2
  rw [mul_zero,add_zero] at hd
  obtain ⟨b,hb,hg⟩ := H.pieces 0 (left_mem_Ico.mpr H.time)
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), (W t+e*t)^2 = I t*K t ∧ (K t/2-e)*√(I t) = C.k := by
    filter_upwards [Ioo_mem_nhdsGT H.time,Ioo_mem_nhdsGT hb] with t hu hb'
    exact exact_inside H he hk hs hz hu (hg _ hb')
  constructor
  · exact tendsto_nhds_unique hd ((hi.mul hc).congr' (hh.mono fun _ h => h.1.symm))
  exact tendsto_nhds_unique (((hc.div_const 2).sub_const e).mul hi.sqrt)
    (tendsto_const_nhds.congr' (hh.mono fun _ h => h.2.symm))

end ThreeBody.Sundman.Arc
