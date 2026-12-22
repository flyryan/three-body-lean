import TurnFieldBoard

/-! Differentiation in the transposed presentation. -/
namespace Three.TurnField
noncomputable section
open LogPole LinePole ZPlane LineChart IsoDerivative Polynomial
variable {K L E : Type*} [Field K] [Field L] [Field E]
  {D Z : E → E} {d : L → L} {ψ : L[X] →+* E} {x y : E}


variable (m : Swap ψ D Z d)
include m

theorem Swap.by_coefficient (p : L[X]) : D (ψ p)=ψ (byCoeff m.coeff p) := by
  induction p using Polynomial.induction_on with
  | C a => rw [byCoeff_C,m.varies]
  | add p q h k => rw [map_add,m.angle.add,h,k,(byCoeff_law m.coeff).add,map_add]
  | monomial n a h =>
    rw [pow_succ,←mul_assoc,prodD (byCoeff_law m.coeff),byCoeff_X,map_mul,
      prodD m.angle,h,m.main,mul_zero,add_zero,mul_zero,add_zero,map_mul]

theorem Swap.by_degree (p : L[X]) : Z (ψ p)=ψ (X*derivative p) := by
  induction p using Polynomial.induction_on with
  | C a => rw [derivative_C,mul_zero,map_zero,m.fixed]
  | add p q h k => rw [map_add,m.scale.add,h,k,map_add,mul_add,map_add]
  | monomial n a h =>
    rw [pow_succ,←mul_assoc,derivative_mul,derivative_X,map_mul,prodD m.scale,h,m.change]
    simp only [map_add,map_mul,map_one]
    ring

theorem Swap.nz : ψ X ≠ 0 :=
  (map_ne_zero_iff _ m.inj).mpr X_ne_zero

theorem Swap.restrict [CharZero L] [CharZero E] (r : Z x=0) :
    ∃ a:L,x=ψ (C a) := by
  let q : E → E := fun y => (ψ X)⁻¹*Z y
  have u : Law q:=m.scale.scale (ψ X)⁻¹
  have e : ∀ p:L[X],q (ψ p)=ψ (derivative p) := by
    intro p
    rw [show q (ψ p)=(ψ X)⁻¹*Z (ψ p) from rfl,m.by_degree,map_mul,
      inv_mul_cancel_left₀ m.nz]
  have g : LineField.Chart ψ q D d := ⟨m.toParameter,u,m.angle,m.coeff,e,m.by_coefficient⟩
  exact LineField.constant g (show q x=0 by rw [show q x=(ψ X)⁻¹*Z x from rfl,r,mul_zero])

end
end Three.TurnField
