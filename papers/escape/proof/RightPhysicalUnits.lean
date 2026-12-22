import RightGramFinal

/-! Divide both position columns by one length and both velocity columns by the same speed. -/
namespace Three.RightPhysical
noncomputable section
open Three RatioLocal SpaceRows RatioMotion RatioNewton RightGram
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z α β γ δ θ η σ ρ : E}
  {X Y V₁ V₂ : V E}


def scaled (r : E) (X : V E) := r⁻¹ • X

omit [CharZero E] in
lemma column (clk : Law H) (l : ∀ i,D i=σ*H i) (n : σ≠0)
    (w : r≠0) (j : H r=r*ρ) (h : D ∘ X=V₁) :
    H ∘ scaled r X=scaled (r*σ) V₁-ρ • scaled r X := by
  funext i
  have s : σ*H (X i)=V₁ i := (l _).symm.trans (congrFun h i)
  change H (r⁻¹*X i)=(r*σ)⁻¹*V₁ i-ρ*(r⁻¹*X i)
  rw [prodD clk,LineResidue.inv clk w,j,←s]
  field_simp
  ring

omit [CharZero E] in
lemma velocity (clk : Law H) (l : ∀ i,D i=σ*H i) (n : σ≠0)
    (w : r≠0) (j : H r=r*ρ) (k : H σ=σ*(W-2*ρ))
    (h : D ∘ V₁=σ^2 • x • (a • X+b • Y)) :
    H ∘ scaled (r*σ) V₁=(ρ-W) • scaled (r*σ) V₁+x • (a • scaled r X+b • scaled r Y) := by
  have u:=mul_ne_zero w n
  funext i
  have s : σ*H (V₁ i)=σ^2*(x*(a*X i+b*Y i)) := (l _).symm.trans (congrFun h i)
  change H ((r*σ)⁻¹*V₁ i)=(ρ-W)*((r*σ)⁻¹*V₁ i)+x*(a*(r⁻¹*X i)+b*(r⁻¹*Y i))
  rw [prodD clk,LineResidue.inv clk u,prodD clk r,j,k]
  have o : H (V₁ i)=σ*(x*(a*X i+b*Y i)) := mul_left_cancel₀ n (by rw [s];ring)
  rw [o]
  field_simp
  ring

omit [CharZero E] in
lemma metric (w : r≠0) (j : X ⋆₃ X=r^2) (n : Y ⋆₃ Y=l^2)
    (h : X ⋆₃ Y=0) : scaled r X ⋆₃ scaled r X=1 ∧
      scaled r Y ⋆₃ scaled r Y=(l/r)^2 ∧ scaled r X ⋆₃ scaled r Y=0 := by
  simp only [scaled,mul_dot,dot_mul,j,n,h,mul_zero]
  refine ⟨?_,?_,trivial⟩ <;> field_simp

end
end Three.RightPhysical
