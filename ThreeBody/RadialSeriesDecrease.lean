module

public import ThreeBody.RadialSeriesEffective
public import ThreeBody.RadialBound

/-! # A decreasing coefficient on the entire approach to zero size -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Sundman.RadialSeries

variable {e k r d t x y z a b f v u T s : ℝ} {n m : ℕ} {I R U B : ℝ → ℝ}

variable {W K : ℝ → ℝ} {good : ℝ → Prop}
  (H : Approach T e good I W K)
include H

/-- Removing the outward energy term leaves an effective radial
coefficient that can only decrease on a collapsing trajectory.
The inequality on kinetic energy is the Cauchy–Schwarz inequality. -/
theorem decreasing (he : 0 ≤ e)
    (hv : ∀ t ∈ Ioo 0 T, good t → (W t+e*t)^2 ≤ I t * K t) :
    AntitoneOn (fun t => effective e (I t) (W t+e*t)) (Ico 0 T) := by
  let R := fun t => W t+e*t
  have ci := H.size.mono Ico_subset_Icc_self
  have cr : ContinuousOn R (Ico 0 T) :=
    H.rate.add (continuousOn_const.mul continuousOn_id)
  have ch : ContinuousOn (fun t => -effective e (I t) (R t)) (Ico 0 T) :=
    (((cr.pow 2).sub (continuousOn_const.mul ci)).div
      (continuousOn_const.mul ci.sqrt) (fun t ht =>
        (mul_pos (by norm_num : (0:ℝ)<2) (sqrt_pos.mpr (H.positive t ht))).ne')).neg
  intro a ha b hb hab
  apply neg_le_neg_iff.mp
  apply H.pieces.compare ha.1 hb.2.le hab
    (ch.mono (fun _ h => ⟨ha.1.trans h.1,h.2.trans_lt hb.2⟩))
  intro t ht hg
  have hu : t ∈ Ioo 0 T := ⟨ha.1.trans_lt ht.1,ht.2.trans hb.2⟩
  have hi := H.positive t (Ioo_subset_Ico_self hu)
  have hr : R t < 0 := H.shrinking he (Ioo_subset_Ico_self hu)
  have di : HasDerivAt I (2*(R t*1)) t := by
    rw [mul_one]
    exact H.size_deriv t hu hg
  have dr : HasDerivAt R ((K t/2+e)*1) t := by
    have h₁ : HasDerivAt R (K t/2+e*1) t :=
      (H.rate_deriv t hu hg).add ((hasDerivAt_id' t).const_mul e)
    rw [mul_one] at h₁ ⊢
    exact h₁
  refine ⟨_,?_,(effective_rate hi di dr).neg⟩
  exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hr.le
      (sub_nonneg.mpr (hv t hu hg))) zero_le_one) (by positivity))

theorem minimum_le (he : 0 ≤ e)
    (hk : ∀ t ∈ Ioo 0 T, good t → k ≤ (K t/2-e) * √(I t))
    (ha : a ∈ Ico 0 T) : k ≤ effective e (I a) (W a+e*a) :=
  (le_effective (H.positive _ ha)).mpr (H.radial_bound he hk ha)

end ThreeBody.Sundman.RadialSeries
