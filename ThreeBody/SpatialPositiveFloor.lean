module

public import ThreeBody.SpatialPositiveClock

/-! # An explicit size bound up to any earlier target time -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

namespace PositiveTime
open ThreeBody.Sundman.RadialSeries
open ThreeBody.Sundman (kappa kappa_pos)

variable {I J : ℝ} {n : ℕ} {X V₀ : Triple3} {D : Set ℝ} {f : ℝ → Triple3}

lemma remaining_bound (hi : 0 < I) (hj : 0 < J)
    (ht : 0 ≤ T) (hs : T < S) (hf : (S-T)*√I ≤ S*√J) :
    remainingFloor I S T ≤ J := by
  have hp := ht.trans_lt hs
  have hn := sub_pos.mpr hs
  have hx : √I*((S-T)/S) ≤ √J := by
    rw [← mul_div_assoc,div_le_iff₀ hp,mul_comm,mul_comm (√J)]
    exact hf
  have hy := pow_le_pow_left₀ (by positivity) hx 2
  rw [mul_pow,sq_sqrt hi.le,sq_sqrt hj.le] at hy
  exact hy

theorem clock_floor (H : Run M e z) (ha : 0 ≤ a) (hle : a ≤ e)
    (hk : 0 < k) (hk₀ : effective a (inertia M (z 0)) (radial (z 0)) ≤ k)
    (ht : 0 ≤ t) (hT : clock M e z t ≤ T)
    (hs : T < Sundman.RadialSeries.lower n a k (inertia M (z 0))) :
    remainingFloor (inertia M (z 0)) (Sundman.RadialSeries.lower n a k (inertia M (z 0))) T
      ≤ inertia M (z t) := by
  have hi := inertia_pos H 0
  have hn := (H.clock_nn ht).trans hT
  apply RadialTime.prevent_dip H ht le_rfl (remaining_le hi hn hs)
  intro u hu hr
  have hu' := inertia_pos H u
  have hc := (H.increasing.monotone hu.2).trans hT
  have hh := lower_clock H ha hle hk hk₀ hu.1 hr n
  have hv := lower_ratio ha hk hu' (fall H (ha.trans hle) le_rfl hu.1 hr) n
  apply remaining_bound hi hu' hn hs
  exact (mul_le_mul_of_nonneg_right
    (sub_le_iff_le_add'.mpr (hh.trans (add_le_add_left hc _))) (sqrt_nonneg _)).trans hv

end PositiveTime

end Horizon

end ThreeBody.Space
