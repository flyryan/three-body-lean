import LineCompareOne

/-! Three simultaneous equations forced by a polynomial of any positive degree -/
namespace Three.LineCompare
noncomputable section
open ZPlane LinePole LineField LogPole Polynomial Locus LineTriple
variable {K E : Type*} [Field K] [Field E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {z b s k t : K} {x y : E} {N : ℕ} {c : ℕ → E} {A B F : Ray K} [CharZero K] [CharZero E]


theorem triple (t₀ : LineField.Chart φ D Z δ) (g : LineTriple.Good δ z b A B F)
    (q : Recurrence D Z (LineTriple.force φ z b A B F) N c) (o : 0 < N) :
    ∃ d k : K, d ≠ 0 ∧ condition δ z (b*ratio δ d) k N A B F ∧
      condition δ z (b*ratio δ d) k N B F A ∧ condition δ z (b*ratio δ d) k N F A B := by
  obtain ⟨d,k,v,e,f⟩ := LineTriple.form t₀ g q
  refine ⟨d,k,v,one t₀ g q o e f,?_⟩
  rw [cycle φ z b A B F] at q e f
  rw [cycle_sum φ z A B F] at f
  refine ⟨one t₀ g.next q o e f,?_⟩
  rw [cycle φ z b B F A] at q e f
  rw [cycle_sum φ z B F A] at f
  exact one t₀ g.next.next q o e f

end
end Three.LineCompare
