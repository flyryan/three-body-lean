import VelocityGapCases

/-! Velocity rigidity for an ordinary orbit and its minimal invariant algebraic family. -/
namespace Three.VelocityGap
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}


open RealPhase.Data.Trace
variable {J : Set ℝ} {P V₀ : ℝ → Triple} {t : ℝ}
    (c : m.CartesianMotion J P V₀) (i : t∈J) (j : area (P t,V₀ t)≠0)
include c i j

theorem arc_symmetry
    (k : (cartEquations (arc J P V₀)).height=(positionEquations (arc J P V₀)).height+5) :
    m.isosceles (hull m (P t,V₀ t)) ∧ m.isosceles (arc J P V₀) := by
  have w : (P t,V₀ t)∈m.shell (m.energy (P t) (V₀ t)) (m.angular (P t) (V₀ t)) :=
    ⟨Trace.valid c _ (holds i),rfl,rfl⟩
  obtain ⟨h₀,h₁⟩ := same_equations c i
  rw [h₀,h₁] at k
  have a := ForceSplit.symmetry (level w) (cart_prime w) (persistent _ _)
    ⟨_,seed w.1,j⟩ k
  refine ⟨a,?_⟩
  obtain ⟨e,d,u,v,b⟩ := a
  exact ⟨e,d,u,v,fun _ y => b _ (contains_arc c i y)⟩

theorem arc_finite (l : Shape.lengths (arc J P V₀)) (b : ¬m.isosceles (arc J P V₀)) :
    (cartEquations (arc J P V₀)).height=(positionEquations (arc J P V₀)).height+6 ∧
      algebraicRates (arc J P V₀) ∧ finiteRates (arc J P V₀) ∧
      algebraicRates (hull m (P t,V₀ t)) ∧ finiteRates (hull m (P t,V₀ t)) := by
  have w : (P t,V₀ t)∈m.shell (m.energy (P t) (V₀ t)) (m.angular (P t) (V₀ t)) :=
    ⟨Trace.valid c _ (holds i),rfl,rfl⟩
  obtain ⟨h₀,h₁⟩ := same_equations c i
  have d : Shape.lengths (hull m (P t,V₀ t)) := by
    rwa [Shape.criterion_lengths,←h₁,←Shape.criterion_lengths]
  have u : ¬m.isosceles (hull m (P t,V₀ t)) := by
    rintro ⟨e,d₁,r₁,v,a⟩
    exact b ⟨e,d₁,r₁,v,fun _ y => a _ (contains_arc c i y)⟩
  obtain ⟨k,e,f⟩ := finite (level w) (cart_prime w) (persistent _ _) ⟨_,seed w.1,j⟩ d u
  rw [←h₀,←h₁] at k
  have a := (rates_iff (arc_prime c i)).mp k
  exact ⟨k,a,rates_finite (at_level c i) (arc_prime c i) a,e,f⟩

theorem arc_unequal (d : unequal m) (l : Shape.lengths (arc J P V₀)) :
    algebraicRates (hull m (P t,V₀ t)) ∧ finiteRates (hull m (P t,V₀ t)) :=
  (arc_finite c i j l (d.none _)).2.2.2

end
end Three.VelocityGap
