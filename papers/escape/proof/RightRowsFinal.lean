import RightRowsDifference

/-! Cancel the two quadratic transverse terms before taking any formal limit. -/
namespace Three.RightRows
noncomputable section
open Three RatioLocal SpaceRows RightGram
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {n o : E}


variable (h₀ : Laws H t ρ W x a b e d J U T)
  (v₀ : Entries H t a b e d α β γ θ K L f g)

variable (w₀ : Order H t e d α β γ θ f g S n i j k l m p)
include h₀ v₀ w₀

lemma residual :
    H ((i*ρ+j*W+k*x)+l)=(2*(ρ-W-1)-n)*((i*ρ+j*W+k*x)+l)+2*(m*ρ+p)*x := by
  have h:=h₀.clk.law
  have u:=defect h₀ v₀ w₀
  have y:=congrArg H u
  have two : H 2=0 := by rw [show (2:E)=1+1 by norm_num,h.add,h.one,zero_add]
  rw [h.sub,prodD h 2,two,h₀.weight,h₀.second,prodD h S,w₀.rate] at y
  apply mul_left_cancel₀ w₀.nz
  linear_combination -y+2*(ρ-W-1)*u+2*x*torque h₀ v₀ w₀

lemma constraint :
    condition (row H α β γ θ K L n i j k l m p) ρ W x=0 := by
  have h:=h₀.clk.law
  have z:=residual h₀ v₀ w₀
  rw [h.add,h.add,h.add,prodD h i,prodD h j,prodD h k,first h₀ v₀,
    second h₀ v₀,h₀.weight] at z
  simp only [condition,row]
  linear_combination z

theorem equations : SpaceRows.System (row H α β γ θ K L n i j k l m p) H ρ W x :=
  ⟨first h₀ v₀,second h₀ v₀,h₀.weight,constraint h₀ v₀ w₀,h₀.nz⟩

end
end Three.RightRows
