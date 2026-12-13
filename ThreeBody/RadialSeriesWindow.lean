module

public import ThreeBody.RadialSeriesFinite

/-! # Two radial clocks enclosing the time remaining until total collision -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Sundman.RadialSeries

variable {e k r d t x y z a b f v u T s : ℝ} {n m : ℕ} {I R U B : ℝ → ℝ}

variable {W K : ℝ → ℝ} {good : ℝ → Prop}
  (H : Approach T e good I W K)
include H

/-- At any earlier observation the remaining time to collapse lies
between the two radial falls. Both comparisons use the actual energy. -/
theorem window (he : 0 ≤ e) (hp : 0 < k)
    (hk : ∀ t ∈ Ioo 0 T, good t → k ≤ (K t/2-e) * √(I t))
    (hv : ∀ t ∈ Ioo 0 T, good t → (W t+e*t)^2 ≤ I t * K t)
    (ha : a ∈ Ico 0 T) :
    T-a ∈ Icc (radialTime e (effective e (I a) (W a+e*a)) (I a))
      (radialTime e k (I a)) := by
  have hi := H.positive a ha
  have h₀ := hp.trans_le (minimum_le H he hk ha)
  constructor
  · apply le_of_tendsto (lower_tendsto he h₀ hi)
    filter_upwards with n
    have ht := lower_finite H he h₀ ha.1 le_rfl ha.2.le
      (fun t ht _ => decreasing H he hv ha ⟨ha.1.trans ht.1.le,ht.2⟩ ht.1.le) n
    rw [H.collision,lower_zero,add_zero] at ht
    exact le_sub_iff_add_le'.mpr ht
  · apply ge_of_tendsto (upper_tendsto he hp hi)
    filter_upwards with n
    have ht := upper_finite H he hp ha.1 le_rfl ha.2.le
      (fun t ht _ => minimum_le H he hk ⟨ha.1.trans ht.1.le,ht.2⟩) n
    rw [H.collision,upper_zero,add_zero] at ht
    exact sub_le_iff_le_add'.mpr ht

/-- If the mass lower bound agrees with the effective coefficient at
one instant then both clock comparisons are exact from that instant. -/
theorem exact_time (he : 0 ≤ e) (hp : 0 < k)
    (hk : ∀ t ∈ Ioo 0 T, good t → k ≤ (K t/2-e) * √(I t))
    (hv : ∀ t ∈ Ioo 0 T, good t → (W t+e*t)^2 ≤ I t * K t)
    (ha : a ∈ Ico 0 T) (h : effective e (I a) (W a+e*a) = k) :
    T-a = radialTime e k (I a) := by
  have hw := window H he hp hk hv ha
  rw [h] at hw
  exact le_antisymm hw.2 hw.1

end ThreeBody.Sundman.RadialSeries
