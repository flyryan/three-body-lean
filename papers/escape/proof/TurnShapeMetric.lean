import TurnShapeRadial

/-! The kinetic quadratic in the logarithmic size derivative. -/
namespace Three.TurnShape
noncomputable section
open ZPlane LogPole LinePole IsoRatio TurnMotion
variable {E : Type*} [Field E] {F D : E → E} {x y u v d α β γ P Q e T S R w b J s : E}


variable {p : E}

theorem lengths (h : N R=γ*s^2) (b : u*R^2= -γ*s*J*p*w)
    (c : v=s*u+J*w) :
    R^4*(u^2+v^2)=J^2*w^2*metric γ R p := by
  have a : v*R^2=J*w*(R^2-N R*p) := by rw [c,h];linear_combination s*b
  have r:=congrArg (fun z:E=>z^2) b
  have t:=congrArg (fun z:E=>z^2) a
  rw [metric]
  unfold N at h t ⊢
  linear_combination r + t - γ*J^2*w^2*p^2*h

variable (m : State F x y u v d α β γ P Q)
include m

theorem metric_value :
    (d/x)^4*(u^2+v^2)=(area x y u v)^2*(x⁻¹)^2*
      metric γ (d/x) (sizeRate (clock F x (y/x) (area x y u v) (d/x) γ) (d/x) x⁻¹) := by
  apply lengths (shape m) _ (right m)
  rw [sizeRate]
  conv_lhs => lhs;rw [left m]
  unfold stretch
  field_simp [m.nx,m.nd]

theorem charges :
    amount P Q x y=α*(x⁻¹)^2/γ*cost γ (P/α) (γ^2*Q/α) (d/x) := by
  rw [amount,cost,shape m]
  field_simp [m.g,m.nx,m.ny,m.a]

end
end Three.TurnShape
