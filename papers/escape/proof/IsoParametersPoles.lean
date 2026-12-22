import IsoParametersShape

/-! The zeros of A+1 are distinct and avoid the two branch points. -/
namespace Three.IsoParameters
noncomputable section
open IsoCover LinePole LogPole LineField Polynomial ZPlane
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K}
  {x y : E} {N : ℕ} {c : ℕ → E} {k j h r s : K}


variable (g : Shape k j)
include g
lemma Shape.avoid : plus k j ≠ 1 ∧ plus k j ≠ -1 ∧ minus k j ≠ 1 ∧ minus k j ≠ -1 := by
  have m:=g.product
  have z:=g.distinct
  refine ⟨fun i=>z ?_,fun i=>z ?_,fun i=>z ?_,fun i=>z ?_⟩
  · rw [i,one_mul] at m
    exact i.trans m.symm
  · rw [i,neg_one_mul] at m
    linear_combination i+m
  · rw [i,mul_one] at m
    exact m.trans i.symm
  rw [i,mul_neg_one] at m
  linear_combination -i-m

omit [CharZero K] in
lemma Shape.sum : shift k j + 1 = 2*k*scale k j := by
  unfold shift scale
  have n:=g.nj
  field_simp
  linear_combination g.relation

omit [CharZero K] in
lemma Shape.read_poles :
    IsoCover.read (shift k j) (scale k j) (plus k j) = -1 ∧
    IsoCover.read (shift k j) (scale k j) (minus k j) = -1 := by
  have f : (plus k j)⁻¹=minus k j := by
    apply mul_left_cancel₀ g.poles.1
    rw [mul_inv_cancel₀ g.poles.1,g.product]
  have w : (minus k j)⁻¹=plus k j := by rw [←f,inv_inv]
  have e : plus k j + minus k j= -2*k := by unfold plus minus;ring
  unfold IsoCover.read
  rw [f,w,add_comm (minus k j) (plus k j),e]
  constructor <;> linear_combination g.sum

omit [CharZero K] in
lemma Shape.read_ends :
    IsoCover.read (shift k j) (scale k j) 1 ≠ 0 ∧
    IsoCover.read (shift k j) (scale k j) (-1) ≠ 0 := by
  unfold IsoCover.read shift scale
  have y := g.nj
  rw [inv_one,inv_neg,inv_one]
  have e := pow_ne_zero 2 (show k+1≠0 from fun u => g.regular.2 (eq_neg_of_add_eq_zero_left u))
  have f := pow_ne_zero 2 (sub_ne_zero.mpr g.regular.1)
  constructor
  · apply ne_of_eq_of_ne _ (div_ne_zero e (pow_ne_zero 2 y))
    field_simp
    ring
  apply ne_of_eq_of_ne _ (div_ne_zero f (pow_ne_zero 2 y))
  field_simp
  ring
end
end Three.IsoParameters
