import ShapeChoiceFinal

/-! Two orthogonal legs and their velocities in units of the first length. -/
namespace Three.RightGram
noncomputable section
open Three RatioLocal SpaceRows RatioMotion 
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z α β γ δ θ η σ ρ : E}
  {X Y V₁ V₂ : V E}


/-- X,Y are divided by the first length. The velocities are divided by
the first length times the rate of change of the logarithm of t. -/
structure Frame (H : E → E) (t ρ W x a b e d : E) (X Y V₁ V₂ : V E) : Prop where
  clk : Clock H t
  nz : x≠0
  gravity : H x=(ρ-2*W-3)*x
  xx : X ⋆₃ X=1
  yy : Y ⋆₃ Y=t^2
  xy : X ⋆₃ Y=0
  px : H ∘ X=V₁-ρ • X
  py : H ∘ Y=V₂-ρ • Y
  vx : H ∘ V₁=(ρ-W) • V₁+x • (a • X+b • Y)
  vy : H ∘ V₂=(ρ-W) • V₂+x • (e • X+d • Y)

variable (n : Frame H t ρ W x a b e d X Y V₁ V₂)
include n

lemma Frame.first : X ⋆₃ V₁=ρ := by
  have k:=congrArg H n.xx
  rw [RatioMotion.dot n.clk.law,n.px,sub_dot,dot_sub,mul_dot,dot_mul,dot_comm V₁,
    n.xx,n.clk.law.one] at k
  linear_combination k/2

lemma Frame.second : Y ⋆₃ V₂=t^2*(ρ+1) := by
  have k:=congrArg H n.yy
  rw [RatioMotion.dot n.clk.law,n.py,sub_dot,dot_sub,mul_dot,dot_mul,dot_comm V₂,
    n.yy,pow_two,prodD n.clk.law,n.clk.moves] at k
  linear_combination k/2

omit [CharZero E] in
lemma Frame.diagonal : Y ⋆₃ V₁= -(X ⋆₃ V₂) := by
  have k:=congrArg H n.xy
  rw [RatioMotion.dot n.clk.law,n.px,n.py,sub_dot,dot_sub,mul_dot,dot_mul,dot_comm V₁,
    n.xy,n.clk.law.zero] at k
  linear_combination k

end
end Three.RightGram
