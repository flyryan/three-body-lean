module

public import ThreeBody.RadialSeriesEarliest

/-! # Testing equality by the kinetic energy in the change of shape -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Sundman.RadialSeries

variable {e k r d t x y z a b f v u T s : ℝ} {n m : ℕ} {I R U B : ℝ → ℝ}

variable {W K : ℝ → ℝ} {good : ℝ → Prop}
  (H : Approach T e good I W K)
include H

lemma rate_at (ht : t ∈ Ioo 0 T) (hg : good t) :
    HasDerivAt (fun x => effective e (I x) (W x+e*x))
      ((W t+e*t) * (I t*K t-(W t+e*t)^2) / (2*√(I t)^3)) t := by
  have di := H.size_deriv t ht hg
  have dr : HasDerivAt (fun x => W x+e*x) (K t/2+e*1) t :=
    (H.rate_deriv t ht hg).add ((hasDerivAt_id' t).const_mul e)
  rw [mul_one] at dr
  rw [←mul_one (W t + e*t)] at di
  rw [←mul_one (K t/2+e)] at dr
  simpa only [mul_one] using effective_rate (H.positive t (Ioo_subset_Ico_self ht)) di dr

lemma coefficient_cont :
    ContinuousOn (fun t => effective e (I t) (W t+e*t)) (Ico 0 T) := by
  have ci := H.size.mono Ico_subset_Icc_self
  exact (((H.rate.add (continuousOn_const.mul continuousOn_id)).pow 2).sub
    (continuousOn_const.mul ci)).div (continuousOn_const.mul ci.sqrt) (fun t ht =>
      (mul_pos (by norm_num : (0:ℝ)<2) (sqrt_pos.mpr (H.positive _ ht))).ne')

theorem coefficient_constant (he : 0 ≤ e)
    (hv : ∀ t ∈ Ioo 0 T, good t → (W t+e*t)^2 ≤ I t * K t)
    (ha : a ∈ Ico 0 T) :
    (∀ b ∈ Ico a T, effective e (I b) (W b+e*b) = effective e (I a) (W a+e*a)) ↔
    ∀ t ∈ Ioo a T, good t → (W t+e*t)^2 = I t * K t := by
  constructor
  · intro h t ht hg
    have hu : t ∈ Ioo 0 T := ⟨ha.1.trans_lt ht.1,ht.2⟩
    have hz : HasDerivAt (fun x => effective e (I x) (W x+e*x)) 0 t := by
      apply (hasDerivAt_const t (effective e (I a) (W a+e*a))).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
      exact h x (Ioo_subset_Ico_self hx)
    have h₀ := (rate_at H hu hg).unique hz
    have hi := H.positive _ (Ioo_subset_Ico_self hu)
    have hr := H.shrinking he (Ioo_subset_Ico_self hu)
    rw [div_eq_zero_iff] at h₀
    have hm := h₀.resolve_right (by positivity)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hr.ne)).symm
  intro h b hb
  have hz : b ∈ Ico 0 T := ⟨ha.1.trans hb.1,hb.2⟩
  apply le_antisymm (decreasing H he hv ha hz hb.1)
  apply H.pieces.compare ha.1 hb.2.le hb.1
    ((coefficient_cont H).mono (fun _ x => ⟨ha.1.trans x.1,x.2.trans_lt hb.2⟩))
  intro t ht hg
  have ht₁ : t ∈ Ioo a T := ⟨ht.1,ht.2.trans hb.2⟩
  have hd := rate_at H ⟨ha.1.trans_lt ht.1,ht₁.2⟩ hg
  rw [h t ht₁ hg, sub_self, mul_zero, zero_div] at hd
  exact ⟨0,le_rfl,hd⟩

end ThreeBody.Sundman.RadialSeries
