import PhaseCountCriterion

/-! All repeated-length patterns, and the alternatives in any family with a polynomial distance identity. -/
namespace Three.PhaseCount
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Axial IsoSample 
variable {E : Type} [Field E] {φ : Phase →+* E} {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  {t : Edge} {F W : E → E} {r : Snapshot}


variable (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (n : ∃ r∈S,area r≠0)
include s p u n

theorem criterion (a : Repeated S) :
    algebraicRates S ↔ IsoSample.Equal S := by
  refine ⟨?_,equal_rates s p u n⟩
  intro v
  by_contra b
  exact PhaseActual.changing s p u n (symmetry s p u a b) b v

theorem dichotomy (a : Shape.lengths S) :
    ((¬Repeated S ∨ IsoSample.Equal S) ∧
      (cartEquations S).height=(positionEquations S).height+6 ∧
      algebraicRates S ∧ finiteRates S) ∨
    (Repeated S ∧ ¬IsoSample.Equal S ∧ m.isosceles S ∧
      (cartEquations S).height=(positionEquations S).height+5 ∧ oneFreeRate S) := by
  by_cases v : algebraicRates S
  · refine .inl ⟨?_,(rates_iff p).mpr v,v,rates_finite s p v⟩
    by_cases b : Repeated S
    · exact .inr ((criterion s p u n b).mp v)
    exact .inl b
  have e:=(VelocityGap.free_iff s p u n v).mpr a
  obtain ⟨b,d⟩:=(repeated_iff s p u n).mp e
  exact .inr ⟨b,d,symmetry s p u b d,e,middle_case s p e⟩

end
end Three.PhaseCount
