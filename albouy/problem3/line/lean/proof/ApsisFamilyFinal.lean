import ApsisFamilyCover

/-! A prime preserved real collinear family at nonzero angular momentum is one Kepler set or the entire shape on the joint level. -/
namespace Three.ApsisFamily
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Umbilic Ruler Axial LineKepler ApsisEnergy
variable {E : Type} [Field E] {φ : Phase →+* E} {m : Data} {h t k : ℝ} {ℓ : V ℝ}
  {r b : Snapshot} {S : Set Snapshot} {P : Ultrafilter State}


lemma single_state (a : S ⊆ ApsisEnergy.locus m t h ℓ)
    (p : m.Persists S) (c : m.algebraicOnEnergy h S)
    (d : fixed m t S) (j : r∈S) : S=hull m r := by
  have s : S ⊆ m.shell h ℓ := fun _ i => (a i).1
  obtain ⟨B,l⟩ := d
  refine Set.Subset.antisymm ?_ (smallest s c p j)
  intro b i
  exact (ApsisEnergy.same (a j)).mpr ⟨a i,(l _ i).trans (l _ j).symm⟩

theorem prime (s : S ⊆ m.shell h ℓ) (g : ℓ≠0) (i : (cartEquations S).IsPrime)
    (p : m.Persists S) (c : m.algebraicOnEnergy h S) (u : Straight S) :
    ∃ t, central m t ∧ S ⊆ ApsisEnergy.locus m t h ℓ ∧
      (S=ApsisEnergy.locus m t h ℓ ∨ ∃ r∈S, S=hull m r) := by
  obtain ⟨t,d,k⟩ := Ruler.same s i p g u
  have l : S ⊆ ApsisEnergy.locus m t h ℓ := fun _ i => ⟨s i,k _ i⟩
  refine ⟨t,d,l,?_⟩
  by_cases b : fixed m t S
  · obtain ⟨r,j⟩ := has_snapshot ((same_prime s).mp i)
    exact Or.inr ⟨r,j,single_state l p c b j⟩
  exact Or.inl (all_states l g i p c b)

end
end Three.ApsisFamily
