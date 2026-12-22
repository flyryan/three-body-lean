import LineMinimalRead

/-! Algebraicity of the moving root forces a recurrence of positive degree -/
namespace Three.LineMinimal
noncomputable section
open ZPlane LinePole Polynomial
variable {E L : Type*} [Field E] [Field L] {D Z : E → E} {F : L → L} {j : E →+* L} {p q : E[X]} {s : L} {H : E} {i n : ℕ}


theorem recurrence (d : Law D) (g : Law Z) (v : Transport j D Z F s H)
    (e : s ≠ 0) (a : AlgebraicOver j s) :
    ∃ n : ℕ, 0 < n ∧ ∃ c : ℕ → E, Recurrence D Z H n c := by
  obtain ⟨p,l⟩ := pick a
  exact ⟨p.natDegree,l.positive,_,rows d g l.monic (l.last e) (exactness d g v e l)⟩

variable {K : Type*} [Field K] [CharZero K] [CharZero E]
  {φ : K[X] →+* E} {δ : K → K} {z b : K} {S : Subring K}
  {x y : ℂ} {a f t : ℝ}

theorem transcendence (w : LineField.Chart φ D Z δ) (o : LineAgreement.Origin δ z S)
    (ι : ℂ →+* K) (l : ∀ u, δ (ι u) = 0) (d : δ b = 0)
    (i : LineNormals.independent x y) (u : 0 < a) (r : 0 < f) (q : 0 < t)
    (v : Transport j D Z F s (LineNormals.kinetic φ ι z b x y a f t)) (e : s ≠ 0) :
    ¬ AlgebraicOver j s := by
  intro h
  obtain ⟨_,m,_,p⟩ := recurrence w.dx w.dy v e h
  exact LineNormals.obstruction w o ι l d i u r q m p

end
end Three.LineMinimal
