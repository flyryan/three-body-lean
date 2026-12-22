import RadialPlaceRadius

/-! Multiply by the two squared longitudinal sums before adding. -/
namespace Three.RadialPlace
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse RadialForm RadialExact
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {T z r x w w₁ w₂ h : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E} {k : ℝ →+* K}
  {P : LineValue.Point K E} {a b c d u v : K} {p : Expr} {A B C : K}

theorem separate (u₀ : u ≠ 0) (v₀ : v≠0) (g : v+u≠0) (j : -v+u≠0)
    (l : residue u v A B=0) (h : residue u (-v) A B=0) : B=0 := by
  have a : (v+u)^2*residue u v A B + (-v+u)^2*residue u (-v) A B=2*u*B/v^2 := by
    unfold residue
    field_simp
    ring
  rw [l,h,mul_zero,mul_zero,add_zero,eq_comm,div_eq_zero_iff] at a
  exact (mul_eq_zero.mp (a.resolve_right (pow_ne_zero 2 v₀))).resolve_left
    (mul_ne_zero two_ne_zero u₀)
end
end Three.RadialPlace
