import ShapeMatchQuotient

/-! The leading cancellation in the coefficient multiplying the radial slope. -/
namespace Three.ShapeMatch
noncomputable section
open Three RatioLocal SpaceRows SpaceForm ShapeRoot
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {g₀ : Clock H s} {n o a₀ b₀ c₀ d₀ A₀ C₀ : E}


variable (z₀ : Start g₀ η c A C M N n c₀ A₀ C₀)
include z₀

lemma numerator : Lead g₀ η ((N+C*c)^2+A^2*(1-c^2)) 0 (-A₀) := by
  have j:=z₀.toStep
  have i:=(Lead.const g₀ η g₀.law.one).sub (z₀.angle.square j)
  have m:=(z₀.delta.square j).add ((z₀.plus.square j).mul i j)
  refine m.congr rfl ?_ ?_
  · rw [z₀.gap]
    ring
  · linear_combination -A₀*z₀.balance

lemma high :
    At g₀ (((N+C*c)^2+A^2*(1-c^2))/η/A) (-1) := by
  have j:=z₀.toStep
  simpa only [neg_div,div_self z₀.sum] using
    ((numerator z₀).cut j).div (z₀.plus.read j) z₀.sum

end
end Three.ShapeMatch
