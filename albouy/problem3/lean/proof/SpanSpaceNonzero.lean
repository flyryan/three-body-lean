import SpanSpaceAngular

/-! The saturated alternatives at nonzero angular momentum have two free velocity parameters. -/
namespace Three.SpanSpace
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}


lemma six (s : S ⊆ m.shell h ℓ) (a : saturated m h ℓ S) (z : S.Nonempty)
    (g : ℓ≠0) :
    (cartEquations S).height=4 ∨ ((cartEquations S).height=6 ∧ onePlane S) := by
  rcases angular s g z a with e|e
  · rw [e]
    exact Or.inl (m.shell_real h ℓ).2.2.2.2
  rw [e]
  exact Or.inr ⟨(Frame.planar_real m h g).2.2.2.2,ℓ,g,fun _ i => i.2⟩

theorem nonzero (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (a : saturated m h ℓ S) (g : ℓ≠0) :
    (cartEquations S).height=(positionEquations S).height+4 := by
  have b := six s a (has_snapshot ((same_prime s).mp p)) g
  have n : ∃ r∈S, area r≠0 := by
    by_contra! v
    have i := lineup_cost s (persists s a) v
    rcases b with b|⟨b,_⟩ <;> rw [b] at i <;> norm_num at i
  apply le_antisymm _ (Freedom.lower s p n)
  rcases b with b|⟨b,j⟩
  · rw [b]
    exact le_add_self
  have f := add_le_add_left (Tilt.rank s p j) 4
  rw [b]
  norm_num at f
  exact f

end
end Three.SpanSpace
