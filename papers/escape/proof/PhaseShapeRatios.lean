import PhaseCancelFinal

/-! At fixed shape the two ratios are time constants and the accelerations are proportional. -/
namespace Three.PhaseShape
noncomputable section
open ZPlane LogPole LinePole IsoRatio TurnMotion
variable {E : Type} [Field E] [CharZero E] {F W D : E → E}
  {X U Y V₀ : V E} {x y u v d s r z a b k : E} {i : Fin 3}
  {α β γ P Q : E} {c : ℝ →+* E} {e : ℝ}


variable (m : Orbit F x y u v d α β γ P Q)
include m

theorem ratios (h : area x y u v=0) :
    F (x/d)=0 ∧ F (x/y)=0 ∧ x*F v=y*F u := by
  have z:=sub_eq_zero.mp h
  have eq : x*F d=d*u := by
    apply mul_left_cancel₀ m.nd
    linear_combination x*distance m - u*m.dist + γ*y*z
  have w:=congrArg F z
  rw [prodD m.law,prodD m.law,m.left,m.right] at w
  refine ⟨?_,?_,by linear_combination w⟩
  · rw [quotient m.law m.nd,m.left,eq]
    field_simp [m.nd]
    ring
  · rw [quotient m.law m.ny,m.left,m.right,z]
    field_simp [m.ny]
    ring

end
end Three.PhaseShape
