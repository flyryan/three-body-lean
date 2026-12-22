import LineKineticTerms

/-! Compute values and both partial derivatives at one physical denominator -/
namespace Three.LineKinetic
noncomputable section
open ZPlane LinePole LineTriple LineChart LineMinimal Polynomial
variable {K E L : Type*} [Field K] [Field E] [Field L] {j : ℂ →+* L} {x z p q : L} {F : L → L} {A B R : Ray ℂ} {a w b : ℂ} {r s t : ℝ} {φ : K[X] →+* E} {ι : ℂ →+* K} {ρ : E →+* L} {β : K} {D Z : E → E} {δ : K → K}


structure Images (j : ℂ →+* L) (x z : L) (φ : K[X] →+* E) (ι : ℂ →+* K)
    (β : K) (ρ : E →+* L) : Prop where
  constant : ∀ u, ρ (φ (C (ι u))) = j u
  first : ρ (φ X) = x
  second : ρ (φ (C β)) = z

variable (m : Images j x z φ ι β ρ)
include m

lemma Images.u (A : Ray ℂ) :
    ρ ((LineNormals.lift ι A).u φ β) = x-j A.a*z := by
  unfold Ray.u LineNormals.lift
  dsimp only
  rw [map_sub,map_sub,map_mul,map_mul,map_mul,m.first,m.constant,m.second]

lemma Images.value (A : Ray ℂ) :
    ρ ((LineNormals.lift ι A).part φ β) = LineKinetic.value j x z A := by
  rw [Ray.part,map_mul,map_inv₀,m.u]
  exact congrArg (· * (x-j A.a*z)⁻¹) (m.constant _)

lemma Images.partial (t : LineField.Chart φ D Z δ) (w : δ β = 1)
    (l : (LineNormals.lift ι A).Fixed δ) :
    ρ (D ((LineNormals.lift ι A).part φ β)) = dx j x z A ∧
    ρ (Z ((LineNormals.lift ι A).part φ β)) = dz j x z A := by
  rw [(LineTriple.split t l w).1,(LineTriple.split t l w).2]
  simp only [map_mul,map_neg,map_pow,map_inv₀,m.u]
  change -(ρ (φ (C (ι A.r)))*(x-j A.a*z)⁻¹^2) = _ ∧
    ρ (φ (C (ι A.a)))*ρ (φ (C (ι A.r)))*(x-j A.a*z)⁻¹^2 = _
  rw [m.constant,m.constant]
  exact ⟨rfl,rfl⟩

end
end Three.LineKinetic
