import SpanSpaceCount

/-! A static geometric characterization of two free velocity parameters on each energy and angular momentum level. -/
namespace Three.SpanSpace
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}


theorem classify (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) :
    (m.Persists S ∧ (cartEquations S).height=(positionEquations S).height+4) ↔
      saturated m h ℓ S :=
  ⟨fun i => (necessary s p c i.1 i.2).2,sufficient s p⟩

theorem nonzero_iff (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (g : ℓ≠0) :
    (m.Persists S ∧ (cartEquations S).height=(positionEquations S).height+4) ↔
      S=m.shell h ℓ ∨ S=Frame.planar m h ℓ := by
  rw [classify s p c]
  refine ⟨angular s g (has_snapshot ((same_prime s).mp p)),?_⟩
  rintro (rfl|rfl) r i t v w
  · exact v
  exact ⟨v,w ℓ i.2⟩

theorem compare (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (u : m.Persists S)
    (k : (cartEquations S).height=(positionEquations S).height+4)
    (v : C ⊆ m.shell h ℓ) :
    C⊆S ↔ ∀ t∈C, ∃ r∈S, below r t :=
  ⟨fun e t j => ⟨t,e j,fun _ g => g⟩,by
    intro e t j
    obtain ⟨r,i,w⟩ := e t j
    exact (classify s p c).mp ⟨u,k⟩ r i t (v j) w⟩

end
end Three.SpanSpace
