module

public import ThreeBody.RadialSeriesCriterion
public import ThreeBody.RadialStart

/-! # The earliest possible time and radial equality at every regular instant -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Sundman.RadialSeries

variable {e k r d t x y z a b f v u T s : ℝ} {n m : ℕ} {I R U B : ℝ → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Masses} {Q V : Bodies E} {q w : ℝ → Bodies E}

theorem radial_eq (hi : 0 < M.spread Q) (hr : M.relative Q V < 0) :
    M.relative Q V ^ 2 = M.spread Q * M.spread V ↔ contracts Q V := by
  constructor
  · intro h
    apply equality_case (M := M) hi (neg_pos.mpr hr)
    rw [Masses.inward,neg_sq,h]
  rintro ⟨c,_,hx,hy⟩
  have v : Radial Q V c := ⟨hx,hy⟩
  rw [← neg_sq, ← Masses.inward,v.inward,v.kinetic]
  ring

/-- The kinetic identity also holds at the initial instant, where
the hypotheses give only the one-sided limit of velocity. -/
theorem initial_kinetic {W K : ℝ → ℝ} {good : ℝ → Prop}
    (H : Approach T e good I W K) (hc : Tendsto K (𝓝[>] 0) (𝓝 (K 0)))
    (h : ∀ t ∈ Ioo 0 T, good t → (W t+e*t)^2 = I t*K t) :
    (W 0)^2 = I 0 * K 0 := by
  have hi : Tendsto I (𝓝[>] 0) (𝓝 (I 0)) :=
    (H.size 0 (left_mem_Icc.mpr H.time.le)).mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT H.time) Ioo_subset_Icc_self))
  have hw : Tendsto W (𝓝[>] 0) (𝓝 (W 0)) :=
    (H.rate 0 (left_mem_Ico.mpr H.time)).mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT H.time) Ioo_subset_Ico_self))
  have ht : Tendsto (fun t => W t+e*t) (𝓝[>] 0) (𝓝 (W 0)) := by
    have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero,add_zero] using hw.add (h₀.const_mul e)
  obtain ⟨b,hb,hg⟩ := H.pieces 0 (left_mem_Ico.mpr H.time)
  apply tendsto_nhds_unique (ht.pow 2)
  apply (hi.mul hc).congr'
  filter_upwards [Ioo_mem_nhdsGT H.time,Ioo_mem_nhdsGT hb] with t hu hb'
  exact (h _ hu (hg t hb')).symm

theorem fastest_kinetic (H : Total M T q w) (he : 0 ≤ M.energyOf (q 0) (w 0)) :
    T = earliest M (q 0) (w 0) ↔
    ∀ t ∈ Ico 0 T, ordinary (q t) →
      (M.relative (q t) (w t))^2 = M.spread (q t) * M.spread (w t) := by
  obtain ⟨W,hw,A⟩ := H.scalar
  have hk := kinetic H A
  have hz := (earliest_iff A he (kappa_pos M) (binding_floor H) hk
    (left_mem_Ico.mpr H.time)).trans (coefficient_constant A he hk (left_mem_Ico.mpr H.time))
  rw [sub_zero,hw,mul_zero,add_zero] at hz
  refine hz.trans ⟨fun h t ht hg => ?_,fun h t ht hg => ?_⟩
  · rcases ht.1.eq_or_lt with rfl|hp
    · have hc : Continuous (M.spread (E := E)) := by unfold Masses.spread Masses.relative; fun_prop
      rw [←hw]
      exact initial_kinetic A (hc.continuousAt.tendsto.comp H.velocities) h
    have hu : t ∈ Ioo 0 T := ⟨hp,ht.2⟩
    rw [←rate_identity H A hu hg]
    exact h t hu hg
  rw [rate_identity H A ht hg]
  exact h t (Ioo_subset_Ico_self ht) hg

end ThreeBody.Sundman.RadialSeries
