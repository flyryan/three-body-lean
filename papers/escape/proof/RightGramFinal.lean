import RightGramSpeed

/-! Five scalar unknowns describe the necessary equations for a changing right triangle. -/
namespace Three.RightGram
noncomputable section
open Three RatioLocal SpaceRows RatioMotion 
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z α β γ δ θ η σ ρ : E}
  {X Y V₁ V₂ : V E}


structure Laws (H : E → E) (t ρ W x a b e d J U T : E) : Prop where
  clk : Clock H t
  nz : x≠0
  weight : H x=(ρ-2*W-3)*x
  radial : H ρ+ρ*W=U+a*x
  other : H ρ+ρ*W=T+d*x-W-2*ρ-2
  spin : H J+W*J=(e-b*t^2)*x/2
  linear : 2*(a-d)*J= -(b*t^2+e)*ρ-H (b*t^2+e)+3*(b*t^2+e)-2*b*t^2
  first : H U=2*(ρ-W)*U+2*(a*ρ-b*J)*x
  second : H T=2*(ρ-W-1)*T+2*(d*(ρ+1)+e*J/t^2)*x

theorem Frame.scalar (n : Frame H t ρ W x a b e d X Y V₁ V₂) :
    Laws H t ρ W x a b e d (X ⋆₃ V₂) (V₁ ⋆₃ V₁) ((V₂ ⋆₃ V₂)/t^2) := by
  have k : V₂ ⋆₃ V₂=t^2*((V₂ ⋆₃ V₂)/t^2):=(mul_div_cancel₀ _ (pow_ne_zero 2 n.clk.nz)).symm
  exact ⟨n.clk,n.nz,n.gravity,n.radius,n.height k,n.angular,n.linear,n.kinetic₁,n.kinetic₂ k⟩

end
end Three.RightGram
