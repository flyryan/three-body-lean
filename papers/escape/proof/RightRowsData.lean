import RightPhysicalFinal

/-! Eliminate the mixed product before using a place of the shape field. -/
namespace Three.RightRows
noncomputable section
open Three RatioLocal SpaceRows RightGram
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {n o : E}


structure Entries (H : E → E) (t a b e d α β γ θ K L f g : E) : Prop where
  gap : a-d≠0
  nz : f≠0
  slope : 2*(a-d)*f= -(b*t^2+e)
  offset : 2*(a-d)*g= -H (b*t^2+e)+3*(b*t^2+e)-2*b*t^2
  alpha : f*α= -H f
  beta : f*β= -g
  gamma : f*γ=(e-b*t^2)/2
  theta : f*θ= -H g
  high : K=d-a+2*(b+e/t^2)*f
  low : L=3*a+d-H (a-d)+2*(b+e/t^2)*g

structure Order (H : E → E) (t e d α β γ θ f g S n i j k l m p : E) : Prop where
  nz : S≠0
  rate : H S=n*S
  first : S*i=α+2
  second : S*j=β+1
  third : S*k=γ-d-2
  fourth : S*l=θ+2
  fifth : S*m=d+1+e/t^2*f
  sixth : S*p=d+1+e/t^2*g

def row (H : E → E) (α β γ θ K L n i j k l m p : E) : Row E :=
  ⟨α,β,γ,θ,K,L,4*j-2*i,H i+(i-4*j)*α+(n+2)*i-2*l,
   H l-4*j+(i-4*j)*θ+(n+2)*l,i-2*j,H j+(n-4)*j+(i-4*j)*β+2*l,
   j*K-k-2*m,H k+(i-4*j)*γ+j*L+(n-1)*k-2*p⟩

variable (h₀ : Laws H t ρ W x a b e d J U T)
  (v₀ : Entries H t a b e d α β γ θ K L f g)
include h₀ v₀

lemma angular : J=f*ρ+g := by
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:E)≠0) v₀.gap)
  linear_combination h₀.linear-ρ*v₀.slope-v₀.offset

lemma energy : H ρ+ρ*W=α*ρ+β*W+γ*x+θ := by
  have j₁:=angular h₀ v₀
  have c:=congrArg H j₁
  rw [h₀.clk.law.add,prodD h₀.clk.law] at c
  apply mul_left_cancel₀ v₀.nz
  linear_combination h₀.spin-c-W*j₁-ρ*v₀.alpha-W*v₀.beta-x*v₀.gamma-v₀.theta

lemma first : H ρ= -ρ*W+(α*ρ+β*W+γ*x+θ) := by
  linear_combination energy h₀ v₀

end
end Three.RightRows
