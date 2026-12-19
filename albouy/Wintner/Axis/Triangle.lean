module

public import Axis.Two

@[expose] public section
noncomputable section
namespace Axis
open Four Finset
variable {F ι : Type} [Field F] {D : Derivation ℤ F F}

variable {m b z : Label→F} {i j k l : Label}


variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation F Γ}

def Dark (v : Valuation F Γ) (b z : Label→F) (i j : Label) :=
  b i≠b j ∧ v (1+proj b z i j ^2)<1

theorem Dark.reverse (u : Dark v b z i j) : Dark v b z j i :=
  ⟨u.1.symm,by rw [proj_reverse]; exact u.2⟩

theorem Dark.unit (u : Dark v b z i j) : v (proj b z i j)=1 := by
  have f : v ((proj b z i j)^2- -1)<1 := by rw [sub_neg_eq_add,add_comm];exact u.2
  have h := same f (by rw [v.map_neg,map_one])
  rw [map_pow] at h
  exact (pow_left_strictMonoOn₀ (n:=2) (by decide)).injOn zero_le zero_le (h.trans (one_pow _).symm)

theorem triangle_bound {A B x y z : F} (a : v A=1) (c : v B=1)
    (m : v (A+B)=1) (g : A*x+B*y=(A+B)*z)
    (p : v (1+x^2)<1) (q : v (1+y^2)<1) (r : v (1+z^2)<1) : v (x-y)<1 := by
  have t : v ((1+x^2)*A*(A+B)+(1+y^2)*B*(A+B)-(1+z^2)*(A+B)^2)<1 := by
    apply v.map_sub_lt (v.map_add_lt (littleMul (littleMul p a.le) m.le)
      (littleMul (littleMul q c.le) m.le))
    exact littleMul r (bpow 2 m.le)
  have e : (1+x^2)*A*(A+B)+(1+y^2)*B*(A+B)-(1+z^2)*(A+B)^2 =
      (x-y)^2*A*B := by
    linear_combination (A*x+B*y+(A+B)*z)*g
  rw [e,map_mul,map_mul,a,c,mul_one,mul_one,map_pow] at t
  by_contra! bad
  exact t.not_ge (one_le_pow₀ bad)

namespace Full
variable (u : Full D m b z) (w : ∀ r∈still D, r≠0 → v r=1)
include u w

theorem side (p : b i≠b j) : v (b i-b j)=1 :=
  w _ ((still D).sub_mem (u.fixed _) (u.fixed _)) (sub_ne_zero.mpr p)

theorem transfer (p : Dark v b z i j) (r : Dark v b z i k) (s : Dark v b z j k) :
    v (proj b z i j - proj b z i k)<1 := by
  rw [proj_reverse b z j i]
  apply triangle_bound (u.side w p.1.symm) (u.side w r.1)
    (by rw [sub_add_sub_cancel];exact u.side w s.1) _ p.reverse.2 r.2 s.2
  rw [sub_add_sub_cancel]
  unfold proj
  rw [mul_div_cancel₀ _ (sub_ne_zero.mpr p.1.symm),
    mul_div_cancel₀ _ (sub_ne_zero.mpr r.1),
    mul_div_cancel₀ _ (sub_ne_zero.mpr s.1),sub_add_sub_cancel]
end Full
end Axis
