import ScaleBoundRank

/-! Three remaining dimension pairs with one free velocity and no isosceles symmetry. -/
namespace Three.ScaleBound
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Polynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
open RealPhase.Data.Frame


theorem classify (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (n : ∃ r∈S, area r≠0) (b : ¬m.isosceles S)
    (t : (cartEquations S).height=(positionEquations S).height+5) :
    ℓ≠0 ∧ ¬Shape.lengths S ∧ oneFreeRate S ∧
    ((¬planeRelation S ∧ Projective.cone S=⊥ ∧
      (positionEquations S).height=1 ∧ (cartEquations S).height=6) ∨
    ((∀ r∈S, inPlane ℓ r) ∧ Projective.cone S=NormalMotion.planar ℓ ∧
      (((positionEquations S).height=2 ∧ (cartEquations S).height=7) ∨
      ((positionEquations S).height=3 ∧ (cartEquations S).height=8)))) := by
  have l : ℓ≠0 := by
    rintro rfl
    exact b (middle_isosceles s p u n t)
  have y := middle_case s p t
  obtain ⟨i,g⟩ := y.1
  have a : ¬algebraicRates S := fun e => g (e i)
  refine ⟨l,fun e => b ((Projective.classify s p u n a).mp e),y,?_⟩
  rcases NormalMotion.classify s p u n l a b with j|j
  · have d := le_antisymm (varying s p u n a b l j.2.2) (middle_position s p u t)
    exact Or.inl ⟨j.2.1,j.1,d,by rw [t,d];norm_num⟩
  obtain ⟨w,k⟩ := extensive s p u n a b l ⟨ℓ,l,j.2.2⟩
  refine Or.inr ⟨w,j.1,?_⟩
  rcases k with d|d
  · exact Or.inl ⟨d,by rw [t,d];norm_num⟩
  exact Or.inr ⟨d,by rw [t,d];norm_num⟩

theorem finite (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (n : ∃ r∈S, area r≠0) (b : ¬m.isosceles S)
    (e : 4≤(positionEquations S).height ∨
      2≤(positionEquations S).height ∧ ℓ≠0 ∧ ¬onePlane S) :
    (cartEquations S).height=(positionEquations S).height+6 ∧
      algebraicRates S ∧ finiteRates S := by
  have t : algebraicRates S := by
    by_contra y
    rcases e with z|⟨z,l,w⟩
    · exact (by norm_num : ¬(4:ℕ∞)≤3) (z.trans (positions s p u n y b))
    exact (by norm_num : ¬(2:ℕ∞)≤1) (z.trans (varying s p u n y b l w))
  exact ⟨(rates_iff p).mpr t,t,rates_finite s p t⟩

end
end Three.ScaleBound
