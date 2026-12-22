import SpaceFluxRates

/-! The spin product uses the velocity difference differentiated before any planar specialization. -/
namespace Three.SpaceFlux
noncomputable section
open Three RatioLocal SpaceRows SpaceForm SpaceGravity RatioMotion RatioForces SpaceSpeeds SpaceTempo
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {X Y V₁ V₂ : V E}


variable (i₀ : SpaceTempo.Frame D H r σ ρ W x c η)
  (m₀ : Motion D X Y V₁ V₂ a b e d r c)
  (k₀ : Scale r σ x a b e d A C M N)
include i₀ m₀ k₀

lemma angular_drift (y : impulse X Y V₁ V₂=r^2*σ*j) :
    H j= -W*j-(C*(1-c^2)+(N+C*c)*c)*x/2 := by
  have p:=m₀.torque
  rw [ang_rate i₀ y,k₀.minus,k₀.gap] at p
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num:(2:E)≠0)
    (pow_ne_zero 3 i₀.radius)) (pow_ne_zero 2 i₀.changing))
  linear_combination p

lemma angular_row (y : impulse X Y V₁ V₂=r^2*σ*j) :
    2*A*j=(N+C*c)*ρ+H (N+C*c)+C*η-3*(N+C*c) := by
  have p:=m₀.tangent
  have v:a-d+(b-e)*c=r^3*σ^2*x*(N+C*c):=by rw [k₀.gap,k₀.minus];ring
  rw [force_rate i₀ v,y,v,k₀.plus,k₀.minus,time_c i₀,time_r i₀] at p
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 5 i₀.radius)
    (pow_ne_zero 3 i₀.changing)) i₀.active)
  linear_combination p

end
end Three.SpaceFlux
