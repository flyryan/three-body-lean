import SpaceFormCross

/-! The first two rate laws have the stated quadratic form. -/
namespace Three.SpaceForm
noncomputable section
open Three RatioLocal SpaceRows 
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E}


variable (h₀ : Laws H c η A C M N ρ W x j U T)
  (v₀ : Coeff H c η A C M N α β γ θ K L f q)
include h₀ v₀

lemma first : H ρ= -ρ*W+(α*ρ+β*W+γ*x+θ) := by
  linear_combination h₀.radial + energy h₀ v₀

lemma second :
    H W=4*ρ^2-2*W^2-6*W-4-4*(α*ρ+β*W+γ*x+θ)+(K*ρ+L)*x := by
  apply mul_left_cancel₀ h₀.nz
  linear_combination compare h₀-4*η*energy h₀ v₀+
    2*(N+C*c)*x*v₀.angle h₀-ρ*x*v₀.high-x*v₀.low

lemma simplified :
    U=α*ρ+β*W+(γ-(M+A*c)/2)*x+θ := by
  linear_combination energy h₀ v₀

end
end Three.SpaceForm
