module

public import Axis.Moments

/-! Elementary estimates for a nonarchimedean valuation normalized to
be trivial on a subfield B. All inequalities use its actual value group. -/
@[expose] public section
noncomputable section
namespace Axis
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ] {v : Valuation E Γ}
    {B : Subfield E} {x y z : E} {r s : Γ}

theorem total {a : Γ} : 0 ≤ a := zero_le
theorem littleMul (a : v x < 1) (b : v y ≤ 1) : v (x*y)<1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (by simpa only [mul_one] using mul_le_mul_right b (v x)) a
theorem mulLittle (a : v x ≤ 1) (b : v y < 1) : v (x*y)<1 := by
  rw [mul_comm];exact littleMul b a
theorem boundedMul (a : v x ≤ 1) (b : v y ≤ 1) : v (x*y)≤1 := by
  rw [map_mul]
  exact le_trans (by simpa only [mul_one] using mul_le_mul_right b (v x)) a
theorem noAmplify (a : v x ≤ 1) (b : v y ≤ r) : v (x*y)≤r := by
  rw [map_mul]
  exact le_trans (by simpa only [one_mul] using mul_le_mul_left a (v y)) b
theorem noAmplify' (a : v x ≤ r) (b : v y ≤ 1) : v (x*y)≤r := by
  rw [mul_comm];exact noAmplify b a

theorem same (a : v (x-y) < 1) (b : v y = 1) : v x = 1 :=
  (v.map_eq_of_sub_lt (a.trans_eq b.symm)).trans b

theorem spaced (a : v x < 1) : v (1+x)=1 :=
  same (by rwa [add_sub_cancel_left]) (map_one v)

theorem neg_spaced (a : v x < 1) : v (1-x)=1 := by
  rw [sub_eq_add_neg]
  exact spaced (by rwa [v.map_neg])

theorem mild (a : v (x-y) < 1) (b : v y ≤ 1) : v x ≤ 1 :=
  (sub_add_cancel x y) ▸ v.map_add_le a.le b

theorem merge (a : v (x-y)≤r) (b : v y≤s) : v x ≤ max r s := by
  simpa only [sub_add_cancel] using v.map_add_le (a.trans (le_max_left r s))
    (b.trans (le_max_right r s))

theorem keep (a : v (x-y)≤r) (b : v y≤r) : v x ≤ r := by
  simpa using merge a b

theorem from_sum (a : v (x+y)≤r) (b : v y≤r) : v x ≤ r := by
  simpa using v.map_sub_le a b

theorem same_of_error (a : v (x-y)≤r) (b : r<v y) : v x=v y :=
  v.map_eq_of_sub_lt (a.trans_lt b)

theorem balance {a b : E} (e : a+b=0) : v a=v b := by
  rw [eq_neg_of_add_eq_zero_left e,v.map_neg]

theorem switch (a : v (x-y) ≤ r) : v (y-x) ≤ r := by rw [v.map_sub_swap]; exact a

theorem scale (a : v (x-y) ≤ r) : v (z*x-z*y) ≤ v z*r := by
  rw [←mul_sub,map_mul]
  exact mul_le_mul_right a _

namespace Zone
variable (h : Zone v B)
include h
theorem le (a : x ∈ B) : v x ≤ 1 := by
  by_cases z : x=0
  · rw [z,map_zero];exact zero_le
  exact (h.fixed a z).le
theorem small (a : x ∈ B) (b : v x < 1) : x=0 := by
  by_contra bad
  exact b.ne (h.fixed a bad)
theorem exact_of_near (a : x ∈ B) (b : y ∈ B) (e : v (x-y)<1) : x=y :=
  sub_eq_zero.mp (h.small (B.sub_mem a b) e)

theorem numeral [xN : Nat.AtLeastTwo n] : v (OfNat.ofNat n : E) ≤ 1 :=
  h.le (ofNat_mem B n)
theorem number [CharZero E] (n : ℕ) [xN : Nat.AtLeastTwo n] :
    v (OfNat.ofNat n : E) = 1 :=
  h.fixed (ofNat_mem B n) (NeZero.ne _)

theorem two [CharZero E] : v (2:E) = 1 := h.number 2

end Zone
end Axis
