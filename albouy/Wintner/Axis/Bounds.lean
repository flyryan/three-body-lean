module

public import Axis.Metric

@[expose] public section
noncomputable section
namespace Axis
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {x y z t : E} {r s : Γ}

theorem bzero : v 0 ≤ 1 := (map_zero v).le.trans zero_le
theorem bone : v 1 ≤ 1 := (map_one v).le
theorem bneg (a : v x ≤ r) : v (-x) ≤ r := by rwa [v.map_neg]
theorem bpow (n : ℕ) (a : v x ≤ 1) : v (x^n) ≤ 1 := by
  rw [map_pow]; exact pow_le_one₀ zero_le a
theorem bdiv (a : v x ≤ r) (b : v y=1) : v (x/y) ≤ r := by
  rwa [map_div₀,b,div_one]
theorem bmul (a : v x ≤ r) (b : v y ≤ s) : v (x*y) ≤ r*s := by
  rw [map_mul]
  exact mul_le_mul' a b
theorem bweak (a : v x < 1) : v x ≤ 1 := a.le
theorem bweak' (a : v x = 1) : v x ≤ 1 := a.le
theorem boundedPow (a : v x ≤ r) (n : ℕ) : v (x^n) ≤ r^n := by
  rw [map_pow]; exact pow_le_pow_left₀ zero_le a n

theorem weaken (a : v x ≤ r) (b : r ≤ s) : v x ≤ s := a.trans b
theorem err_trans (a : v (x-y)≤r) (b : v (y-z)≤r) : v (x-z) ≤ r := by
  simpa only [sub_add_sub_cancel] using v.map_add_le a b
theorem err_sum (a : v (x-y)≤r) (b : v (z-t)≤r) : v (x+z-(y+t)) ≤ r := by
  rw [show x+z-(y+t)=x-y+(z-t) by ring]; exact v.map_add_le a b
theorem err_product (a : v (x-y)≤r) (b : v (z-t)≤r) (hy : v y ≤ 1) (hz : v z ≤ 1) :
    v (x*z-y*t)≤r := by
  rw [show x*z-y*t=(x-y)*z+y*(z-t) by ring]
  exact v.map_add_le (noAmplify' a hz) (noAmplify hy b)

theorem weaker {m n : ℕ} (u : r ≤ 1) (h : m≤n) : r^n ≤ r^m :=
  pow_le_pow_of_le_one zero_le u h
theorem lower {m n : ℕ} (u : r < 1) (a : 0<r) (h : m<n) : r^n < r^m :=
  by
    have lt := mul_lt_mul_of_pos_right u (pow_pos a m)
    rw [one_mul,←pow_succ'] at lt
    exact (weaker u.le h).trans_lt lt

theorem absorb (u : r< 1) (a : s ≤ max (r*s) t') : s ≤ t' := by
  rcases le_max_iff.mp a with l|l
  · by_cases z : s=0
    · rw [z];exact zero_le
    have q := mul_lt_mul_of_pos_right u (pos_of_ne_zero z)
    rw [one_mul] at q
    exact (q.not_ge l).elim
  exact l

macro "bnd " h:term : tactic =>
  `(tactic| repeat' first
      | assumption | exact bzero | exact bone
      | exact bweak (by assumption) | exact bweak' (by assumption)
      | exact Zone.numeral $h | exact Zone.number $h _
      | apply Valuation.map_add_le | apply Valuation.map_sub_le
      | apply bneg | apply boundedMul | apply bpow | apply bdiv)
end Axis
