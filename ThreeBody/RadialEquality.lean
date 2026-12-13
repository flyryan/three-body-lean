module

public import ThreeBody.BindingGap
public import ThreeBody.Equilateral

/-! # Rigidity of the inward-speed inequality at nonnegative energy -/
@[expose] public section
noncomputable section
open Set Real Filter
open scoped Topology
namespace ThreeBody.Sundman
namespace Approach

variable {I W K : ℝ → ℝ} {T e t k : ℝ} {good : ℝ → Prop}
variable (H : Approach T e good I W K) (he : 0 ≤ e)
variable (hk : ∀ a ∈ Ioo 0 T, good a → k ≤ (K a/2-e)*√(I a))
include H he hk

/-- Any equality at the start persists until the collision, including
across the permitted binary continuations. -/
theorem radial_rigidity (h₀ : (W 0)^2 ≤ 2*e*I 0+2*k*√(I 0))
    (ht : t ∈ Ioo 0 T) (hg : good t) :
    (K t/2-e)*√(I t) = k := by
  let r := fun a => W a+e*a
  let f := fun a => 2*e*I a+2*k*√(I a)-(r a)^2
  have ha : 0 ≤ f 0 := by simpa [f,r,sub_nonneg] using h₀
  have hh : HasDerivAt f 0 t := by
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with a ha'
    have hm : f 0 ≤ f a := H.comparison he hk (left_mem_Ico.mpr H.time)
      (Ioo_subset_Ico_self ha') ha'.1.le
    exact le_antisymm (sub_nonpos.mpr (H.radial_bound he hk (Ioo_subset_Ico_self ha')))
      (ha.trans hm)
  have hr : r t < 0 := H.shrinking he (Ioo_subset_Ico_self ht)
  have hi := H.positive t (Ioo_subset_Ico_self ht)
  have dr : HasDerivAt r (K t/2+e*1) t :=
    (H.rate_deriv t ht hg).add ((hasDerivAt_id' t).const_mul e)
  have di : HasDerivAt I (2*r t) t := H.size_deriv t ht hg
  have hd : HasDerivAt f (2*r t*(k/√(I t)-(K t/2-e))) t := by
    convert! ((di.const_mul (2*e)).add
      ((di.sqrt hi.ne').const_mul (2*k))).sub (dr.pow 2) using 1
    field_simp
    ring
  have h := sub_eq_zero.mp ((mul_eq_zero.mp (hd.unique hh)).resolve_left
    (mul_ne_zero (by norm_num) hr.ne))
  exact ((div_eq_iff (sqrt_pos.mpr hi).ne').mp h).symm

theorem radial_initial (h₀ : (W 0)^2 ≤ 2*e*I 0+2*k*√(I 0))
    (hc : Tendsto K (𝓝[>] 0) (𝓝 (K 0))) :
    (K 0/2-e)*√(I 0) = k := by
  have hi : Tendsto I (𝓝[>] 0) (𝓝 (I 0)) :=
    (H.size 0 (left_mem_Icc.mpr H.time.le)).mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT H.time) Ioo_subset_Icc_self))
  obtain ⟨b,hb,hg⟩ := H.pieces 0 (left_mem_Ico.mpr H.time)
  apply tendsto_nhds_unique (((hc.div_const 2).sub_const e).mul hi.sqrt)
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsGT H.time,Ioo_mem_nhdsGT hb] with t hu hb'
  exact (H.radial_rigidity he hk h₀ hu (hg _ hb')).symm

end Approach

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {Q V : Bodies E}

theorem EventuallyCollides.rigid (h : EventuallyCollides M Q V) (he : 0 ≤ M.energyOf Q V)
    (hd : M.inward Q V^2 ≤ 2*M.energyOf Q V*M.spread Q+2*kappa M*√(M.spread Q)) :
    Uniform.equilateral Q ∧ Sundman.contracts Q V := by
  suffices hs : Uniform.equilateral Q from ⟨hs,h.contracts hs he⟩
  obtain ⟨T,q,v,H,rfl,rfl⟩ := h
  obtain ⟨W,hw,A⟩ := H.scalar
  rw [Masses.inward,neg_sq,← hw] at hd
  have hk : ∀ t ∈ Ioo 0 T, ordinary (q t) →
      kappa M ≤ (M.spread (v t)/2-M.energyOf (q 0) (v 0))*√(M.spread (q t)) := by
    intro t ht hg
    rw [← H.conservation (Ioo_subset_Ico_self ht) hg]
    simp only [Masses.energyOf,sub_sub_cancel]
    exact minimum M hg
  have hc : Continuous (M.spread (E := E)) := by unfold Masses.spread Masses.relative; fun_prop
  have hh := A.radial_initial he hk hd (hc.continuousAt.tendsto.comp H.velocities)
  simp only [Masses.energyOf,sub_sub_cancel] at hh
  exact binding_rigid H.start hh.le

theorem exclude_boundary (he : 0 ≤ M.energyOf Q V) (hn : ¬Uniform.equilateral Q)
    (hd : M.inward Q V^2 ≤ 2*M.energyOf Q V*M.spread Q+2*kappa M*√(M.spread Q)) :
    ¬EventuallyCollides M Q V := fun h => hn (h.rigid he hd).1

end ThreeBody.Sundman
