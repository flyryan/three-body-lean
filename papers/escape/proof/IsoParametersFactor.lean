import IsoParametersFixed

/-! Factorization of the two rational denominators. -/
namespace Three.IsoParameters
noncomputable section
open IsoCover LinePole LogPole LineField Polynomial ZPlane
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K}
  {x y : E} {N : ℕ} {c : ℕ → E} {k j h r s : K}


omit [CharZero K] [CharZero E] in
lemma factors (i : Function.Injective φ) (g : Shape k j) :
    (coordinate φ k j + 1) * φ X =
      φ (C (scale k j)) * (gap φ (plus k j) * gap φ (minus k j)) := by
  have q : φ (C (plus k j))*φ (C (minus k j)) = 1 := by
    rw [←map_mul,←map_mul,g.product,map_one,map_one]
  have m : shift k j + 1 = -(scale k j * (plus k j+minus k j)) := by
    rw [g.sum,plus,minus]
    ring
  have n := congrArg (fun r => φ (C r)) m
  simp only [map_add,map_neg,map_mul,map_one] at n
  have w:=nzX i
  rw [coordinate,IsoCover.base,gap,gap,map_sub,map_sub]
  have u : (φ X)⁻¹*φ X=1 := inv_mul_cancel₀ w
  linear_combination φ X*n + φ (C (scale k j))*u - φ (C (scale k j))*q

omit [CharZero K] [CharZero E] in
lemma factors_alt (i : Function.Injective φ) :
    (φ X-(φ X)⁻¹) * φ X = gap φ 1 * gap φ (-1) := by
  simp only [gap,map_sub,map_neg,map_one]
  rw [sub_mul,inv_mul_cancel₀ (nzX i)]
  ring

omit [CharZero K] [CharZero E] in
lemma clear (i : Function.Injective φ) (g : Shape k j) :
    coordinate φ k j + 1 ≠ 0 ∧ φ X-(φ X)⁻¹ ≠ 0 := by
  constructor
  · apply left_ne_zero_of_mul (b:=φ X)
    rw [factors i g]
    exact mul_ne_zero ((map_ne_zero_iff _ i).mpr (C_ne_zero.mpr g.nonzero))
      (mul_ne_zero (nz_gap i _) (nz_gap i _))
  apply left_ne_zero_of_mul (b:=φ X)
  rw [factors_alt i]
  exact mul_ne_zero (nz_gap i _) (nz_gap i _)
end
end Three.IsoParameters
