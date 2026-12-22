import LevelCriterionPlane

/-! A sharp existence test for a single ordinary arc, and the size of the exceptional launches. -/
namespace Three.LevelCriterion
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame EveryLevel LevelChart
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r : Snapshot} {I : Set ℝ} {Q V₀ : ℝ → Triple} {s : ℝ}


theorem ordinary (m : Data) (h : ℝ) (ℓ : V ℝ) :
    (∃ I Q V₀, m.CartesianMotion I Q V₀ ∧ (0 : ℝ) ∈ I ∧ (Q 0,V₀ 0) ∈ m.shell h ℓ ∧
      cartEquations (Trace.arc I Q V₀) = cartEquations (m.shell h ℓ)) ↔ ℓ ≠ 0 := by
  refine ⟨?_,fun l => ?_⟩
  · rintro ⟨I,Q,V,a,j,k,e⟩
    exact nonzero a j k e
  obtain ⟨r,p⟩ := prescribe m h l
  obtain ⟨I,Q,V,j,e,a⟩ := p.2.1
  exact ⟨I,Q,V,a,j,by rw [e];exact p.1,(p.2.2.1 a j e).2⟩

theorem exceptions (m : Data) (h : ℝ) (l : ℓ ≠ 0) :
    ∃ C : Set (Set Snapshot), C.Countable ∧
      (∀ S∈C, S.Nonempty ∧ S ⊂ m.shell h ℓ ∧ m.Persists S ∧ m.algebraicOnEnergy h S ∧
        6 ≤ (cartEquations S).height) ∧
      (∀ r ∈ m.shell h ℓ, (¬Physical m h ℓ r ↔ ∃ S ∈ C, r ∈ S)) ∧
      widespread m h ℓ (fun r => ¬∃ S ∈ C, r ∈ S) ∧
      (∃ S ∈ C, ∃ r ∈ S, inPlane ℓ r) := by
  refine ⟨Thin.catalogue m h ℓ,Thin.countable m h ℓ,fun _ k => Thin.properties k,?_,?_,?_⟩
  · intro r k
    rw [level_iff k,and_iff_right l,not_not]
  · exact typical.mono (typical_launch m h l) fun _ p z k =>
      ((level_iff k.1).mp (p z k)).2
  obtain ⟨r,k,t,v⟩ := (both m h l).2
  have e : ∃ S ∈ Thin.catalogue m h ℓ, r ∈ S := by
    by_contra z
    exact v ((level_iff k).mpr ⟨l,z⟩)
  obtain ⟨S,b,y⟩ := e
  exact ⟨S,b,r,y,t⟩

end
end Three.LevelCriterion
