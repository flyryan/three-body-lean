import SpaceFluxTorque

/-! Recover the normalized radial and mixed products without Gram determinant assumptions. -/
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


lemma radial (y : average V₁ V₂=r^2*σ^2*U) :
    H ρ= -ρ*W+U+(M+A*c)*x/2 := by
  have p:r*2*(average V₁ V₂)+(a+d+(b+e)*c)=2*r*((D r)^2+r*D (D r)):=by
    unfold average
    linear_combination m₀.first+m₀.second
  rw [time_rr i₀,time_r i₀,k₀.sum,k₀.plus,y] at p
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 i₀.radius)
    (pow_ne_zero 2 i₀.changing))
  linear_combination -p/2

lemma mixed (y : average V₁ V₂=r^2*σ^2*U) (a₀ : V₁ ⋆₃ V₂=r^2*σ^2*T) :
    2*(T-c*U)=η*(2+2*ρ+W)-A*(1-c^2)*x := by
  have p:=cross_rate m₀
  rw [time_cc i₀,time_r i₀,time_c i₀,k₀.plus,y,a₀] at p
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 i₀.radius)
    (pow_ne_zero 2 i₀.changing))
  linear_combination p

end
end Three.SpaceFlux
