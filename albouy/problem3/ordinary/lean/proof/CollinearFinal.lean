import CollinearCover

/-! A complete static description of the zero-angular-momentum case with one algebraically free velocity. -/
namespace Three.Collinear
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {σ : Edge → ℝ} {J : V ℝ → Prop} {U : V ℝ}


theorem one_rate (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) :
    (m.Persists S ∧ (cartEquations S).height=(positionEquations S).height+5) ↔
      Description m h S ∨ ((∃ r∈S, area r≠0) ∧ Place.Description m h S) := by
  constructor
  · rintro ⟨u,k⟩
    by_cases a : Ruler.Straight S
    · exact Or.inl ((Collinear.classify s p c).mp ⟨u,a,k⟩).2
    have b : ∃ r∈S, area r≠0 := by by_contra! g;exact a g
    exact Or.inr ⟨b,(Place.classify s p c b).mp ⟨u,k⟩⟩
  rintro (d|⟨b,d⟩)
  · obtain ⟨u,_,k⟩ := (Collinear.classify s p c).mpr ⟨rfl,d⟩
    exact ⟨u,k⟩
  exact (Place.classify s p c b).mpr d

theorem rigidity (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S)
    (u : m.Persists S) (k : (cartEquations S).height=(positionEquations S).height+5)
    (v : C ⊆ m.shell h 0) (j : (cartEquations C).IsPrime)
    (e : m.algebraicOnEnergy h C) (l : m.Persists C)
    (w : (cartEquations C).height=(positionEquations C).height+5) :
    S=C ↔ positions S=positions C := by
  refine ⟨fun i => congrArg Place.positions i,fun i => ?_⟩
  exact Set.Subset.antisymm ((Collinear.maximal v j e l w s u).mpr i.le)
    ((Collinear.maximal s p c u k v l).mpr i.ge)

end
end Three.Collinear
