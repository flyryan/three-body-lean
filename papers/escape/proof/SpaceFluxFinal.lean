import SpaceFluxMixed

/-! All normalized rows hold under the vector Newton equations on a changing clock. -/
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


lemma kinetic_drift (y : impulse X Y V₁ V₂=r^2*σ*j) (h : average V₁ V₂=r^2*σ^2*U) :
    H U=2*(ρ-W)*U+((M+A*c)*ρ+A*η/2-C*j)*x := by
  have p:=mean m₀
  rw [kin_rate i₀ h,k₀.sum,k₀.plus,k₀.minus,y,time_r i₀,time_c i₀] at p
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 5 i₀.radius)
    (pow_ne_zero 3 i₀.changing))
  linear_combination p

lemma product_drift (y : impulse X Y V₁ V₂=r^2*σ*j) (h : V₁ ⋆₃ V₂=r^2*σ^2*T) :
    H T=2*(ρ-W)*T+(M*(c*ρ+η/2)+N*j+A*ρ)*x := by
  have p:=SpaceSpeeds.product m₀
  rw [kin_rate i₀ h,k₀.sum,k₀.gap,k₀.plus,y,time_r i₀,time_c i₀] at p
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 5 i₀.radius)
    (pow_ne_zero 3 i₀.changing))
  linear_combination p

theorem laws :
    SpaceForm.Laws H c η A C M N ρ W x (angular r σ (impulse X Y V₁ V₂))
      (kinetic r σ (average V₁ V₂)) (kinetic r σ (V₁ ⋆₃ V₂)) :=
  ⟨i₀.law,i₀.shape,i₀.rate,i₀.nz,i₀.active,i₀.weight,radial i₀ m₀ k₀ (kin_eq i₀ _),
    angular_drift i₀ m₀ k₀ (ang_eq i₀ _),angular_row i₀ m₀ k₀ (ang_eq i₀ _),
    mixed i₀ m₀ k₀ (kin_eq i₀ _) (kin_eq i₀ _),
    kinetic_drift i₀ m₀ k₀ (ang_eq i₀ _) (kin_eq i₀ _),
    product_drift i₀ m₀ k₀ (ang_eq i₀ _) (kin_eq i₀ _)⟩

end
end Three.SpaceFlux
