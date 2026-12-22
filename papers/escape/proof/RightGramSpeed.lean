import RightGramTorque

/-! Radial equations and squared velocity readings on both legs. -/
namespace Three.RightGram
noncomputable section
open Three RatioLocal SpaceRows RatioMotion 
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z α β γ δ θ η σ ρ : E}
  {X Y V₁ V₂ : V E}


variable (n : Frame H t ρ W x a b e d X Y V₁ V₂)
include n

lemma Frame.radius : H ρ+ρ*W=V₁ ⋆₃ V₁+a*x := by
  have k:=congrArg H n.first
  rw [RatioMotion.dot n.clk.law,n.px,n.vx,sub_dot,mul_dot] at k
  simp only [dot_add,dot_mul,n.xx,n.xy,n.first] at k
  linear_combination -k

lemma Frame.height (v : V₂ ⋆₃ V₂=t^2*T) :
    H ρ+ρ*W=T+d*x-W-2*ρ-2 := by
  have k:=congrArg H n.second
  rw [RatioMotion.dot n.clk.law,n.py,n.vy,sub_dot,mul_dot,prodD n.clk.law (t^2),
    n.clk.law.add,n.clk.law.one] at k
  simp only [dot_add,dot_mul,n.yy,dot_comm Y X,n.xy,n.second,v] at k
  rw [pow_two,prodD n.clk.law,n.clk.moves] at k
  apply mul_left_cancel₀ (pow_ne_zero 2 n.clk.nz)
  linear_combination -k

lemma Frame.kinetic₁ : H (V₁ ⋆₃ V₁)=2*(ρ-W)*(V₁ ⋆₃ V₁)+2*(a*ρ-b*(X ⋆₃ V₂))*x := by
  rw [RatioMotion.dot n.clk.law,dot_comm (H ∘ V₁),n.vx]
  simp only [dot_add,dot_mul,dot_comm V₁ X,dot_comm V₁ Y,n.first,n.diagonal]
  ring

lemma Frame.kinetic₂ (v : V₂ ⋆₃ V₂=t^2*T) :
    H T=2*(ρ-W-1)*T+2*(d*(ρ+1)+e*(X ⋆₃ V₂)/t^2)*x := by
  have k:=congrArg H v
  rw [RatioMotion.dot n.clk.law,dot_comm (H ∘ V₂),n.vy,prodD n.clk.law (t^2)] at k
  simp only [dot_add,dot_mul,dot_comm V₂ X,dot_comm V₂ Y,n.second,v] at k
  rw [pow_two,prodD n.clk.law,n.clk.moves] at k
  have e₁:=n.clk.nz
  field_simp
  linear_combination -k

end
end Three.RightGram
