import RightRowsData

/-! The difference of the kinetic equations gives the logarithmic acceleration of the clock. -/
namespace Three.RightRows
noncomputable section
open Three RatioLocal SpaceRows RightGram
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {n o : E}


variable (h₀ : Laws H t ρ W x a b e d J U T)
  (v₀ : Entries H t a b e d α β γ θ K L f g)

include h₀ in
lemma compare : H W=4*ρ^2-2*W^2-6*W-4-4*(H ρ+ρ*W)+
    ((d-a)*ρ+3*a+d-H (a-d)+2*(b+e/t^2)*J)*x := by
  have k : T-U=W+2*ρ+2+(a-d)*x := by linear_combination h₀.radial-h₀.other
  have n:=h₀.clk.law
  have q:=congrArg H k
  have two : H 2=0 := by rw [show (2:E)=1+1 by norm_num,n.add,n.one,zero_add]
  rw [n.sub,n.add,n.add,n.add,prodD n 2,two,prodD n (a-d),h₀.weight,
    h₀.first,h₀.second] at q
  rw [show e*J/t^2=e/t^2*J by ring] at q
  linear_combination -q+2*(ρ-W)*k+2*h₀.other

include h₀ v₀
lemma second : H W=4*ρ^2-2*W^2-6*W-4-4*(α*ρ+β*W+γ*x+θ)+(K*ρ+L)*x := by
  rw [compare h₀,energy h₀ v₀,angular h₀ v₀,v₀.high,v₀.low]
  ring

variable (w₀ : Order H t e d α β γ θ f g S n i j k l m p)
include w₀

lemma defect : T-2*x=S*((i*ρ+j*W+k*x)+l) := by
  linear_combination energy h₀ v₀-h₀.other-ρ*w₀.first-W*w₀.second-x*w₀.third-w₀.fourth

lemma torque : d+1+(d+1)*ρ+e*J/t^2=S*(m*ρ+p) := by
  rw [angular h₀ v₀]
  linear_combination -ρ*w₀.fifth-w₀.sixth

end
end Three.RightRows
