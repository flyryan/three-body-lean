module

public import Axis.Bounds

/-! An algebra of bounded elements represented to absolute precision r. -/
@[expose] public section
noncomputable section
namespace Axis
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {x y z t : E} {r s : Γ}


structure Approx (v : Valuation E Γ) (r : Γ) (x y : E) : Prop where
  error : v (x-y) ≤ r
  left : v x ≤ 1
  right : v y ≤ 1

namespace Approx
variable {x' y' : E}

theorem sameValue (h : Approx v r x y) (l : r<1) (b : v y=1) : v x=1 :=
  same (h.error.trans_lt l) b

theorem of_error (h : v (x-y) ≤ r) (l : r<1) (b : v y ≤ 1) : Approx v r x y :=
  ⟨h,mild (h.trans_lt l) b,b⟩
theorem of_eq (a : x=y) (b : v y ≤ 1) : Approx v r x y := by
  subst x; exact ⟨by rw [sub_self,map_zero];exact zero_le,b,b⟩
theorem const (a : v x ≤ 1) : Approx v r x x := of_eq rfl a
theorem small (h : v x ≤ r) (l : r≤1) : Approx v r x 0 :=
  ⟨by rwa [sub_zero],h.trans l,bzero⟩
theorem symm (h : Approx v r x y) : Approx v r y x :=
  ⟨switch h.error,h.right,h.left⟩
theorem trans (a : Approx v r x y) (b : Approx v r y z) : Approx v r x z :=
  ⟨err_trans a.error b.error,a.left,b.right⟩
theorem weaken (a : Approx v r x y) (b : r ≤ s) : Approx v s x y :=
  ⟨a.error.trans b,a.left,a.right⟩
theorem mul (a : Approx v r x x') (b : Approx v r y y') : Approx v r (x*y) (x'*y') :=
  ⟨err_product a.error b.error a.right b.left,boundedMul a.left b.left,boundedMul a.right b.right⟩
theorem add (a : Approx v r x x') (b : Approx v r y y') : Approx v r (x+y) (x'+y') :=
  ⟨err_sum a.error b.error,v.map_add_le a.left b.left,v.map_add_le a.right b.right⟩
theorem neg (a : Approx v r x x') : Approx v r (-x) (-x') := by
  exact ⟨by rw [neg_sub_neg]; exact (switch a.error),bneg a.left,bneg a.right⟩
theorem sub (a : Approx v r x x') (b : Approx v r y y') : Approx v r (x-y) (x'-y') := by
  simpa only [sub_eq_add_neg] using add a b.neg
theorem pow (a : Approx v r x x') (n : ℕ) : Approx v r (x^n) (x'^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const bone
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul a
theorem inv (a : Approx v r x x') (l : r<1) (u : v x'=1) : Approx v r x⁻¹ x'⁻¹ := by
  have u' := a.sameValue l u
  have nx := v.pos_iff.mp (by rw [u'];exact zero_lt_one)
  have nx' := v.pos_iff.mp (by rw [u];exact zero_lt_one)
  refine ⟨?_,by rw [map_inv₀,u',inv_one],by rw [map_inv₀,u,inv_one]⟩
  rw [inv_sub_inv nx nx',map_div₀,map_mul,u',u,one_mul,div_one]
  exact switch a.error
theorem div (a : Approx v r x x') (b : Approx v r y y') (l : r<1)
    (u : v y'=1) : Approx v r (x/y) (x'/y') := by
  simpa only [div_eq_mul_inv] using a.mul (b.inv l u)
end Approx

end Axis
