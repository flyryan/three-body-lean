module

public import Axis.Nonradial

@[expose] public section
noncomputable section
namespace Axis
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {x y z t : E} {r s : Γ}

variable {ι : Type} {A : Cluster ι B} {R : Rest ι B} {ξ P : E}


theorem part_small (a : r<1) (d : 0<r) (e : s≤max (max (max (r^4) (r^2*s))
    (s^3)) (r^3)) (p : s<1) : s≤r^3 := by
  by_contra! f
  have g := (pow_pos d 3).trans f
  exact e.not_gt (max_lt (max_lt (max_lt ((next_small a d).trans f)
    (by simpa using mul_lt_mul_of_pos_right (pow_small a (by decide : 0<2)) g))
    (by simpa only [pow_one] using lower p g (by decide : 1<3))) f)

theorem part_square (a : r<1) (d : 0<r) (e : s^2≤max (max (max (r^4) (r^2*s))
    (s^3)) (r^3)) (p : s<1) : s≤r := by
  by_contra! f
  have g := d.trans f
  have q : r^2≤s^2 := pow_le_pow_left₀ zero_le f.le _
  exact e.not_gt (max_lt (max_lt (max_lt ((lower a d (by decide : 2<4)).trans_le q)
    (mul_lt_mul_of_pos_right (by simpa only [pow_one] using
      (lower a d (by decide : 1<2)).trans (by simpa using f : r^1<s)) g |>.trans_eq (pow_two _).symm))
    (next_small p g)) ((next_small a d).trans_le q))

variable [CharZero E] [IsAlgClosed E]
namespace Conflict
variable (u : Conflict v A R ξ y P)
include u
theorem grad_bound (a : A.Ordinary) :
    v (A.m 2*(3/4)*y+A.m 3*(-15/16)*y^2) ≤
    max (max (max (v ξ^4) (v ξ^2*v y)) (v y^3)) (v ξ^3) :=
  merge (switch (u.nearG a)) u.G_small

theorem small_y (a : A.Ordinary) (m : A.m 2≠0) : v y≤v ξ^3 := by
  by_cases z : y=0
  · rw [z,map_zero];exact zero_le
  have b : v (A.m 2*(3/4))=1 := by
    rw [map_mul,u.h.fixed (A.m_fixed 2) m,exact_quot u.h 3 4,one_mul]
  have d : v (A.m 3*(-15/16))≤1 := by
    rw [neg_div,map_mul,v.map_neg,exact_quot u.h 15 16,mul_one]
    exact u.h.le (A.m_fixed 3)
  have c : v (A.m 2*(3/4)*y+A.m 3*(-15/16)*y^2)=v y := by
    have k := noAmplify d (map_pow v y 2).le
    have f : v (A.m 2*(3/4)*y) = v y := by rw [map_mul,b,one_mul]
    have g : v (A.m 3*(-15/16)*y^2) < v y := k.trans_lt
      (by simpa only [pow_one] using lower u.s (v.pos_iff.mpr z) (by decide : 1<2))
    apply Eq.trans _ f
    exact v.map_eq_of_sub_lt (by rwa [add_sub_cancel_left,f])
  have h := u.grad_bound a
  rw [c] at h
  exact part_small u.r u.pos h u.s

theorem other_y (a : A.Ordinary) (m : A.m 2=0) (n : A.m 3≠0) : v y≤v ξ := by
  have h := u.grad_bound a
  rw [m,zero_mul,zero_mul,zero_add,neg_div,map_mul,map_mul,
    u.h.fixed (A.m_fixed 3) n,v.map_neg,exact_quot u.h 15 16,map_pow,one_mul,one_mul] at h
  exact part_square u.r u.pos h u.s
end Conflict
end Axis
