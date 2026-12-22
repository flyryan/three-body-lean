import IsoGlobalBound

/-! The residue of an exact rational derivative at the origin is zero. -/
namespace Three.IsoGlobal
noncomputable section
open IsoResidue LinePole LogPole LineField Locus Polynomial ZPlane
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K}
  {p : K[X]} {x y A H L : E} {N : ℕ} {c : ℕ → E} {a b : K} {S : Subring E}


omit [CharZero K] [CharZero E] in
lemma derivative_inv (t : LineField.Chart φ D Z δ) :
    D (φ X)⁻¹ = - (φ X ^ 2)⁻¹ := by
  have n:φ X≠0:=(map_ne_zero_iff _ t.inj).mpr X_ne_zero
  have u := prodD t.dx (φ X) (φ X)⁻¹
  rw [mul_inv_cancel₀ n,t.dx.one,t.variable.1,one_mul] at u
  apply mul_left_cancel₀ n
  rw [show φ X * - (φ X ^ 2)⁻¹ = - (φ X)⁻¹ by field_simp]
  linear_combination -u

theorem zero (t : LineField.Chart φ D Z δ) (e : D x = φ (C b)/φ X) :
    b=0 := by
  have n:φ X≠0:=(map_ne_zero_iff _ t.inj).mpr X_ne_zero
  by_contra v
  have l : φ X*(φ (C b)/φ X)∈atPrime φ prime_X := by
    rw [mul_div_cancel₀ _ n]
    exact image _ _ _
  have w:=t.no_simple prime_X e l
  have i:=fromUnits t.inj prime_X C v
  have g:φ (C b)≠0:=(map_ne_zero_iff _ t.inj).mpr (C_ne_zero.mpr v)
  apply nonunit t.inj prime_X
  have y := (atPrime φ prime_X).mul_mem w i
  rwa [div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ g,one_mul] at y

theorem exact_form (t : LineField.Chart φ D Z δ)
    (w : φ X ^ 2 * x ∈ φ.range) (s : bounded φ x) (e : D L=x) :
    ∃ a d : K, x = φ (C a) + φ (C d) / (φ X)^2 := by
  obtain ⟨r,k,g,u⟩:=laurent t w s
  have j : D (L - φ (C r) * φ X + φ (C g) * (φ X)⁻¹) = φ (C k)/φ X := by
    rw [t.dx.add,t.dx.sub,prodD t.dx,prodD t.dx,(t.value _).1,(t.value _).1,
      t.variable.1,derivative_inv t,e,u]
    simp only [div_eq_mul_inv]
    ring
  rw [zero t j,map_zero,map_zero,zero_div,add_zero] at u
  exact ⟨r,g,u⟩
end
end Three.IsoGlobal
