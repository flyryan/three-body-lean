import SphereCover

/-! At zero angular momentum all free-velocity prime families are maximal above their real positions. -/
namespace Three.Sphere
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}


theorem cover (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (u : m.Persists S)
    (k : (cartEquations S).height=(positionEquations S).height+4 ∨
      ℓ=0 ∧ (cartEquations S).height=(positionEquations S).height+5)
    (v : C ⊆ m.shell h ℓ) (l : m.Persists C) :
    C ⊆ S ↔ Place.positions C ⊆ Place.positions S := by
  rcases k with z|⟨rfl,z⟩
  · exact Sphere.maximal s p c u z v l
  exact Collinear.maximal s p c u z v l

lemma choice (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (n : ¬algebraicRates S) :
    (cartEquations S).height=(positionEquations S).height+4 ∨
      (cartEquations S).height=(positionEquations S).height+5 := by
  by_cases a : Ruler.Straight S
  · rcases Collinear.dichotomy s p u a with ⟨_,k,_⟩|⟨_,b,_⟩
    · exact Or.inr k
    exact False.elim (n b)
  have b : ∃ r∈S, area r≠0 := by by_contra! g;exact a g
  rcases rate_trichotomy s p u b with ⟨k,_⟩|⟨k,_⟩|⟨_,b,_⟩
  · exact Or.inl k
  · exact Or.inr k
  exact False.elim (n b)

theorem free (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (u : m.Persists S) (n : ¬algebraicRates S)
    (v : C ⊆ m.shell h 0) (l : m.Persists C) :
    C ⊆ S ↔ Place.positions C ⊆ Place.positions S :=
  cover s p c u ((Sphere.choice s p u n).imp_right fun k => ⟨rfl,k⟩) v l

theorem rigidity (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (u : m.Persists S) (n : ¬algebraicRates S)
    (v : C ⊆ m.shell h 0) (j : (cartEquations C).IsPrime)
    (e : m.algebraicOnEnergy h C) (l : m.Persists C) (a : ¬algebraicRates C) :
    S=C ↔ Place.positions S=Place.positions C := by
  refine ⟨fun i => congrArg Place.positions i,fun i => ?_⟩
  exact Set.Subset.antisymm ((Sphere.free v j e l a s u).mpr i.le)
    ((Sphere.free s p c u n v l).mpr i.ge)

end
end Three.Sphere
