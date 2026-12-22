import LineKineticSums

/-! The precise time change and the velocity ratio equation -/
namespace Three.LineKinetic
noncomputable section
open ZPlane LinePole LineTriple LineChart LineMinimal Polynomial
variable {K E L : Type*} [Field K] [Field E] [Field L] {j : ℂ →+* L} {x z p q : L} {F : L → L} {A B R : Ray ℂ} {a w b : ℂ} {r s t : ℝ} {φ : K[X] →+* E} {ι : ℂ →+* K} {ρ : E →+* L} {β : K} {D Z : E → E} {δ : K → K}


variable [CharZero L]

lemma quotient (v : Law F) (t : p ≠ 0) (u : q ≠ 0) :
    time F q (p/q) =
      p/q * ((F p / 2)/(p*q) - p/q*((F q/2)/(p*q))) := by
  rw [time,div_eq_mul_inv,prodD v,LineResidue.inv v u]
  field_simp
  ring

theorem transport
    (m : Images j x z φ ι β ρ) (l : Laws j x z p q F b A B R)
    (d : LineField.Chart φ D Z δ)
    (g : LineTriple.Good δ β (ι b) (LineNormals.lift ι A) (LineNormals.lift ι B)
      (LineNormals.lift ι R))
    (e : p ≠ 0) (u : q ≠ 0)
    (v : ∀ f, time F q (ρ f) = ρ (Z f) + p/q*ρ (D f)) :
    Transport ρ D Z (time F q) (p/q) (H φ ι β b A B R) := by
  refine ⟨l.time_law,v,?_⟩
  rw [quotient l.law e u,ratio,ratio,map_div₀,map_div₀,image_energy m l,
    image_first m l d g,image_second m l d g]

end
end Three.LineKinetic
