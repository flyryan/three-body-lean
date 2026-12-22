import SpaceFormRates

/-! The last polynomial identity is the derivative of the reconstructed kinetic term. -/
namespace Three.SpaceForm
noncomputable section
open Three RatioLocal SpaceRows 
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E}


variable (h₀ : Laws H c η A C M N ρ W x j U T)
  (v₀ : Coeff H c η A C M N α β γ θ K L f q)
include h₀ v₀

lemma polynomial :
    condition (row H α β γ θ K L f q (M+A*c) C A η) ρ W x=0 := by
  have t:=congrArg H (simplified h₀ v₀)
  rw [h₀.law.add,h₀.law.add,h₀.law.add,prodD h₀.law α,prodD h₀.law β,
    prodD h₀.law (γ-(M+A*c)/2),h₀.weight,h₀.kinetics,first h₀ v₀,second h₀ v₀,
    v₀.angle h₀,simplified h₀ v₀] at t
  simp only [condition,row]
  linear_combination -t

theorem equations : SpaceRows.System (row H α β γ θ K L f q (M+A*c) C A η) H ρ W x :=
  ⟨first h₀ v₀,second h₀ v₀,h₀.weight,polynomial h₀ v₀,h₀.active⟩

end
end Three.SpaceForm
