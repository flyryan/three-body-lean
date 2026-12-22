import IsoParametersFactor

/-! The original homogeneous potential has the required four simple poles. -/
namespace Three.IsoParameters
noncomputable section
open IsoCover LinePole LogPole LineField Polynomial ZPlane
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K}
  {x y : E} {N : ℕ} {c : ℕ → E} {k j h r s : K}


omit [CharZero K] [CharZero E] in
lemma expression (i : Function.Injective φ) (g : Shape k j) (h r s : K) :
    energy φ k j h r s = φ (C h) +
      IsoCover.field φ (plus k j) (minus k j) (r / scale k j) s := by
  have l:=mul_ne_zero (nz_gap i (plus k j)) (nz_gap i (minus k j))
  have m:=mul_ne_zero (nz_gap i 1) (nz_gap i (-1))
  have n:φ (C (scale k j)) ≠ 0 := (map_ne_zero_iff _ i).mpr (C_ne_zero.mpr g.nonzero)
  obtain ⟨f,q⟩:=clear i g
  rw [energy,IsoCover.field,pair,pair,
    show φ (C (r / scale k j))=φ (C r)/φ (C (scale k j)) from
      map_div₀ (φ.comp C) _ _]
  congr 1
  congr 1
  · apply (div_eq_div_iff f l).mpr
    apply mul_right_cancel₀ n
    rw [mul_assoc (φ (C r)/φ (C (scale k j))),mul_right_comm (_/_),div_mul_cancel₀ _ n]
    linear_combination -φ (C r) * factors i g
  apply (div_eq_div_iff q m).mpr
  linear_combination -φ (C s) * factors_alt i

omit [CharZero K] [CharZero E] in
lemma speed_ne (i : Function.Injective φ) (t : LineField.Chart φ D Z δ) (g : Shape k j) :
    D (coordinate φ k j)≠0 := by
  rw [coordinate,speed t]
  apply mul_ne_zero ((map_ne_zero_iff _ i).mpr (C_ne_zero.mpr g.nonzero))
  intro w
  have m:=nzX i
  apply (clear i g).2
  have y : 1=(φ X^2)⁻¹ := sub_eq_zero.mp w
  field_simp at y ⊢
  linear_combination y
end
end Three.IsoParameters
