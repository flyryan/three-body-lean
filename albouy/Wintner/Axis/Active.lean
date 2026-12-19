module

public import Axis.Branch

/-! Resolved active terms and their transverse variation. -/
@[expose] public section
noncomputable section
namespace Axis
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {x y z t : E} {r s : Γ}


def square (t y : E) := (1+y)*(1+t*(1+y)/2)
def cube (v : Valuation E Γ) (t y : E) := (branch v (square t y))⁻¹ ^ 3
def valA (v : Valuation E Γ) (t y : E) :=
  cube v t y*((1+t*(1+y))*square t y)
def gradA (v : Valuation E Γ) (t y : E) := cube v t y*(-1/2)
def U (t : E) := (1+t)/(1+t/2)
def W (t : E) := (t/2)/(1+t/2)

variable [CharZero E]
theorem square_error (h : Zone v B) (_a : v t<1) (b : v y<1) :
    v (square t y-1) ≤ max (v t) (v y) := by
  unfold square
  rw [show (1+y)*(1+t*(1+y)/2)-1=t*(1+y)^2/2+y by ring]
  exact v.map_add_le ((bdiv (noAmplify' le_rfl (by bnd h)) h.two).trans
    (le_max_left _ _)) (le_max_right _ _)

theorem base_error (h : Zone v B) (a : v t<1) :
    Approx v (v t) (1+t/2) 1 := by
  apply Approx.of_error _ a bone
  rw [add_sub_cancel_left]
  exact bdiv le_rfl h.two

theorem U_error (h : Zone v B) (a : v t<1) :
    Approx v (v t) (U t) 1 := by
  have b : Approx v (v t) (1+t) 1 :=
    Approx.of_error (by rw [add_sub_cancel_left]) a bone
  simpa only [U,div_one] using b.div (base_error h a) a (map_one v)
theorem W_error (h : Zone v B) (a : v t<1) :
    Approx v (v t) (W t) 0 := by
  have b := Approx.small (bdiv (le_rfl : v t ≤ _) h.two) a.le
  simpa only [W,div_one] using b.div (base_error h a) a (map_one v)

variable [IsAlgClosed E]

theorem cube_error (h : Zone v B) (a : v t<1) (b : v y<1) :
    Approx v (max (v t) (v y)) (cube v t y) 1 := by
  have u := max_lt a b
  have m := branch_error h (square_error h a b) u
  simpa only [cube,inv_one,one_pow] using (m.inv u (map_one v)).pow 3

theorem cube_eq (h : Zone v B) (a : v t<1) (b : v y<1) :
    cube v t y ^ 2 * square t y ^ 3 = 1 := by
  have T := max_lt a b
  obtain ⟨e,-⟩ := choose_branch ((square_error h a b).trans_lt T)
  unfold cube
  rw [←pow_mul,mul_comm 3 2,pow_mul,inv_pow,e,←mul_pow,inv_mul_cancel₀,one_pow]
  exact unit_nz (same ((square_error h a b).trans_lt T) (map_one v))

theorem cube_base (h : Zone v B) (a : v t<1) :
    Approx v (v t) (cube v t 0) 1 := by
  simpa only [map_zero,max_eq_left zero_le] using cube_error h a (by simp : v 0 < 1)

theorem cube_ratio (h : Zone v B) (a : v t<1) (b : v y<1) :
    v (cube v t y/cube v t 0-1)<1 ∧
    (cube v t y/cube v t 0)^2 * (1+(U t*y+W t*y^2))^3 = 1 := by
  have s := max_lt a b
  have d := cube_error h a b
  have u := cube_base h a
  have m := d.div (u.weaken (le_max_left _ _)) s (map_one v)
  refine ⟨by simpa only [div_one] using m.error.trans_lt s,?_⟩
  have N := unit_nz ((base_error h a).sameValue a (map_one v))
  have f : 1+(U t*y+W t*y^2) = square t y / square t 0 := by
    unfold square U W
    simp only [add_zero,mul_one,one_mul]
    have two : 2+t ≠ 0 := by
      intro e
      apply N; linear_combination e/2
    field_simp
    ring
  rw [f,div_pow,div_pow,div_mul_div_comm,cube_eq h a b,cube_eq h a (by simp),div_one]

end Axis
