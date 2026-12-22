import RightGramState

/-! The two cross derivatives fix the mixed kinetic entry and angular rate. -/
namespace Three.RightGram
noncomputable section
open Three RatioLocal SpaceRows RatioMotion 
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z α β γ δ θ η σ ρ : E}
  {X Y V₁ V₂ : V E}


variable (n : Frame H t ρ W x a b e d X Y V₁ V₂)
include n

omit [CharZero E] in
lemma Frame.turn : H (X ⋆₃ V₂)=V₁ ⋆₃ V₂-W*(X ⋆₃ V₂)+e*x := by
  rw [RatioMotion.dot n.clk.law,n.px,n.vy,sub_dot,mul_dot]
  simp only [dot_add,dot_mul,n.xx,n.xy]
  ring

omit [CharZero E] in
lemma Frame.back : H (Y ⋆₃ V₁)=V₁ ⋆₃ V₂-W*(Y ⋆₃ V₁)+b*t^2*x := by
  rw [RatioMotion.dot n.clk.law,n.py,n.vx,sub_dot,mul_dot,dot_comm V₂]
  simp only [dot_add,dot_mul,n.yy,dot_comm Y X,n.xy]
  ring

omit [CharZero E] in
lemma Frame.mixed : V₁ ⋆₃ V₂ + V₁ ⋆₃ V₂= -((b*t^2+e)*x) := by
  have k:=n.back
  rw [n.diagonal,n.clk.law.neg,n.turn] at k
  linear_combination -k

lemma Frame.angular : H (X ⋆₃ V₂)+W*(X ⋆₃ V₂)=(e-b*t^2)*x/2 := by
  rw [n.turn]
  linear_combination n.mixed/2

lemma Frame.coupled :
    H (V₁ ⋆₃ V₂)=2*(ρ-W)*(V₁ ⋆₃ V₂)+
      x*((a-d)*(X ⋆₃ V₂)+b*t^2*(ρ+1)+e*ρ) := by
  rw [RatioMotion.dot n.clk.law,n.vx,n.vy]
  simp only [dot_add,dot_mul,add_dot,mul_dot,dot_comm V₁ X,dot_comm V₁ Y,n.first,n.second,
    n.diagonal]
  ring

lemma Frame.linear :
    2*(a-d)*(X ⋆₃ V₂)= -(b*t^2+e)*ρ-H (b*t^2+e)+3*(b*t^2+e)-2*b*t^2 := by
  have k:=congrArg H n.mixed
  rw [n.clk.law.add,n.clk.law.neg,prodD n.clk.law,n.gravity,n.coupled] at k
  apply mul_right_cancel₀ n.nz
  linear_combination k-2*(ρ-W)*n.mixed

end
end Three.RightGram
