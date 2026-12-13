module

public import ThreeBody.PhysicalClock

/-! # Equality in the radial size comparison -/
@[expose] public section
noncomputable section
open Set Real Filter
open scoped Topology
namespace ThreeBody.Sundman.Arc
variable {C : Arc} {I W K : ℝ → ℝ} {T e t b : ℝ} {good : ℝ → Prop}
variable (H : Approach T e good I W K)
variable (he : C.e ≤ e)
variable (hk : ∀ a ∈ Ioo 0 T, good a → C.k ≤ (K a/2-e)*√(I a))
variable (hb : b ∈ Ioo 0 (2*π)) (ht : C.elapsed b = T)
variable (hi : I 0 = C.radius b ^ 2)
include H he hk hb ht hi

lemma excess_zero (ha : t ∈ Ioc 0 b) : C.excess T I t = 0 := by
  have hz : C.Reach T b := ⟨hb,ht.le⟩
  have ha' := hz.earlier ha.1 ha.2
  have hp := C.radius_pos hb
  have hq := C.radius_pos ha'.angle
  have h₁ := compare H he hk ha'
  have h₂ := excess_mono H he hk ha.1 hz ha.2
  have h₃ : C.excess T I b = 0 := by
    rw [excess,show C.time T b = 0 from sub_eq_zero.mpr ht.symm,hi,
      sq,mul_div_cancel_right₀ _ hp.ne',sub_self]
  rw [h₃] at h₂
  refine le_antisymm h₂ ?_
  rw [excess,sub_nonneg,le_div_iff₀ hq,← sq]
  exact h₁

lemma zero_ordinary (ha : t ∈ Ioo 0 b) (hg : good (C.time T t)) :
    C.J T e I W t = 0 := by
  have hz : C.Reach T b := ⟨hb,ht.le⟩
  have ha' := hz.earlier ha.1 ha.2.le
  have hd : HasDerivAt (C.excess T I) 0 t := by
    apply (hasDerivAt_const t 0).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ha.1 ha.2] with s hs
    exact excess_zero H he hk hb ht hi (Ioo_subset_Ioc_self hs)
  have hl := (excess_deriv H ha'.angle (hz.interior ha.1 ha.2) hg).unique hd
  have hr := C.radius_pos ha'.angle
  have hd' := (div_eq_zero_iff.mp hl).resolve_right (sq_pos_of_pos hr).ne'
  exact (mul_eq_zero.mp hd').resolve_left (div_pos hr C.speed).ne'

theorem equality :
    C.e = e ∧ -W 0 = C.radius b*C.velocity b := by
  have hz : C.Reach T b := ⟨hb,ht.le⟩
  have hf : C.time T b = 0 := sub_eq_zero.mpr ht.symm
  obtain ⟨s,hs,hg⟩ := H.pieces 0 (left_mem_Ico.mpr H.time)
  have hn : ∀ᶠ u in 𝓝[<] b, u ∈ Ioo 0 b ∧ good (C.time T u) := by
    have hc := (C.time_cont T).continuousAt (x := b)
    rw [ContinuousAt,hf] at hc
    filter_upwards [Ioo_mem_nhdsLT hb.1,mem_nhdsWithin_of_mem_nhds
      (hc.eventually (gt_mem_nhds hs))] with u hu h
    exact ⟨hu,hg _ ⟨(hz.interior hu.1 hu.2).1,h⟩⟩
  have hj : C.J T e I W b = 0 := by
    have hh := (J_cont H (half_pos hb.1) hz) b (right_mem_Icc.mpr (half_lt_self hb.1).le)
    have hc : Tendsto (C.J T e I W) (𝓝[<] b) (𝓝 (C.J T e I W b)) :=
      hh.mono_left (nhdsWithin_le_of_mem
        (mem_of_superset (Ioo_mem_nhdsLT (half_lt_self hb.1)) Ioo_subset_Icc_self))
    apply tendsto_nhds_unique hc
    apply tendsto_const_nhds.congr'
    filter_upwards [hn] with u h
    exact (zero_ordinary H he hk hb ht hi h.1 h.2).symm
  obtain ⟨u,hu,hgu⟩ := hn.exists
  have hd : HasDerivAt (C.J T e I W) 0 u := by
    apply (hasDerivAt_const u 0).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with w hw
    refine le_antisymm ((J_mono H he hk hw.1 hz hw.2.le).trans_eq hj) ?_
    exact J_nonneg H he hk (hz.earlier hw.1 hw.2.le)
  have ha := hz.earlier hu.1 hu.2.le
  have h₁ := hz.interior hu.1 hu.2
  have hr := C.radius_pos ha.angle
  have hm := (J_deriv H ha.angle h₁ hgu).unique hd
  have hl := (mul_eq_zero.mp hm).resolve_left (div_pos hr C.speed).ne'
  have hf' := radial_tangent (H.positive _ ha.physical) C.k_pos hr (hk _ h₁ hgu)
  refine ⟨le_antisymm he ?_,?_⟩
  · apply le_of_mul_le_mul_left _ hr
    linarith only [hl,hf',C.energy ha.angle]
  have hp := C.radius_pos hb
  rw [J,hf,hi] at hj
  apply mul_left_cancel₀ hp.ne'
  linarith only [hj]

end ThreeBody.Sundman.Arc
