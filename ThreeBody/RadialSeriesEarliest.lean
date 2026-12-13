module

public import ThreeBody.RadialSeriesOrder

/-! # Exactly when a collapse attains its earliest possible time -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Sundman.RadialSeries

variable {e k r d t x y z a b f v u T s : ℝ} {n m : ℕ} {I R U B : ℝ → ℝ}

variable {W K : ℝ → ℝ} {good : ℝ → Prop}
  (H : Approach T e good I W K)
include H

/-- If the earliest prediction is attained there can be no later
decrease of the effective coefficient. A decrease would force the
remaining motion to take strictly longer. -/
theorem earliest_constant (he : 0 ≤ e) (hp : 0 < k)
    (hk : ∀ t ∈ Ioo 0 T, good t → k ≤ (K t/2-e) * √(I t))
    (hv : ∀ t ∈ Ioo 0 T, good t → (W t+e*t)^2 ≤ I t * K t)
    (ha : a ∈ Ico 0 T) (hx : T-a = radialTime e (effective e (I a) (W a+e*a)) (I a))
    (hb : b ∈ Ico a T) :
    effective e (I b) (W b+e*b) = effective e (I a) (W a+e*a) := by
  have hz : b ∈ Ico 0 T := ⟨ha.1.trans hb.1,hb.2⟩
  have h₁ := hp.trans_le (minimum_le H he hk ha)
  have h₂ := hp.trans_le (minimum_le H he hk hz)
  have mono := decreasing H he hv
  refine (mono ha hz hb.1).eq_or_lt.resolve_right ?_
  intro hlt
  have htime := (time_strict he h₂ hlt (H.positive b hz)).trans_le (window H he hp hk hv hz).1
  have hs := le_of_tendsto_of_tendsto'
    ((lower_tendsto he h₁ (H.positive a ha)).const_add a)
    ((lower_tendsto he h₁ (H.positive b hz)).const_add b)
    (lower_finite H he h₁ ha.1 hb.2.le hb.1
      (fun t ht _ => mono ha ⟨ha.1.trans ht.1.le,ht.2.trans hb.2⟩ ht.1.le))
  linarith only [hs,hx,htime]

theorem earliest_iff (he : 0 ≤ e) (hp : 0 < k)
    (hk : ∀ t ∈ Ioo 0 T, good t → k ≤ (K t/2-e) * √(I t))
    (hv : ∀ t ∈ Ioo 0 T, good t → (W t+e*t)^2 ≤ I t * K t)
    (ha : a ∈ Ico 0 T) :
    T-a = radialTime e (effective e (I a) (W a+e*a)) (I a) ↔
    ∀ b ∈ Ico a T, effective e (I b) (W b+e*b) = effective e (I a) (W a+e*a) := by
  refine ⟨fun h _ hb => earliest_constant H he hp hk hv ha h hb,fun h => ?_⟩
  apply le_antisymm _ (window H he hp hk hv ha).1
  have h₀ := hp.trans_le (minimum_le H he hk ha)
  apply ge_of_tendsto (upper_tendsto he h₀ (H.positive a ha))
  filter_upwards with n
  have ht := upper_finite H he h₀ ha.1 le_rfl ha.2.le
    (fun t ht _ => (h t (Ioo_subset_Ico_self ht)).symm.le) n
  rw [H.collision,upper_zero,add_zero] at ht
  exact sub_le_iff_le_add'.mpr ht

end ThreeBody.Sundman.RadialSeries
