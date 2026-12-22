import TurnProjectFinal

/-! A rational presentation in the scaling variable, with angular coefficients. -/
namespace Three.TurnField
noncomputable section
open LogPole LinePole ZPlane LineChart IsoDerivative Polynomial
variable {K L E : Type*} [Field K] [Field L] [Field E]
  {D Z : E → E} {d : L → L} {ψ : L[X] →+* E} {x y : E}


structure Swap (ψ : L[X] →+* E) (D Z : E → E) (d : L → L) : Prop extends Parameter ψ where
  angle : Law D
  scale : Law Z
  coeff : Law d
  main : D (ψ X)=0
  change : Z (ψ X)=ψ X
  varies : ∀ b,D (ψ (C b))=ψ (C (d b))
  fixed : ∀ b,Z (ψ (C b))=0

variable {φ : L[X] →+* E} {δ : L → L}

theorem commute (t : LineField.Chart φ D Z δ) (x : E) : D (Z x)=Z (D x) := by
  have law₁:=law_bracket t.dx t.dy
  have i : bracket D Z (φ X)=0 := by
    rw [bracket,t.variable.1,t.variable.2,t.dx.zero,t.dy.one,sub_zero]
  have j (u:L) : bracket D Z (φ (C u))=0 := by
    rw [bracket,(t.value _).1,(t.value _).2,(t.value _).1,t.dy.zero,sub_zero]
  exact sub_eq_zero.mp (t.toParameter.generate law₁.field i j x)

end
end Three.TurnField
