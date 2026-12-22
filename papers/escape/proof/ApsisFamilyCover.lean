import ApsisFamilyMotion

/-! If the orientation is not fixed, every compatible state in the signed shape belongs to the family. -/
namespace Three.ApsisFamily
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Umbilic Ruler Axial LineKepler ApsisEnergy
variable {E : Type} [Field E] {φ : Phase →+* E} {m : Data} {h t k : ℝ} {ℓ : V ℝ}
  {r b : Snapshot} {S : Set Snapshot} {P : Ultrafilter State}


theorem all_states (a : S ⊆ ApsisEnergy.locus m t h ℓ) (g : ℓ≠0)
    (i : (cartEquations S).IsPrime) (p : m.Persists S)
    (c : m.algebraicOnEnergy h S) (n : ¬fixed m t S) :
    S=ApsisEnergy.locus m t h ℓ := by
  have s : S ⊆ m.shell h ℓ := fun _ j => (a j).1
  obtain ⟨P,k,_⟩ := Jacobi.generic (W:=relative '' S) ((same_prime s).mp i)
  have w : Ruler.At m h ℓ S (germAt P) := ⟨s,k⟩
  refine Set.Subset.antisymm a ?_
  intro b j
  obtain ⟨l,o⟩ := orientation w n a g j
  have r := lift w a g p j l o
  rw [w.kernel] at r
  have z : relative b∈Zeros (equationsOf S) :=
    ⟨b.1.admissible.mpr j.1.1.1,fun _ t => r t⟩
  rw [physical_closed s c] at z
  obtain ⟨x,u,d⟩ := z
  have f := congrArg m.restore d
  rw [m.restore_rel (s u).1,m.restore_rel j.1.1] at f
  exact f ▸ u

end
end Three.ApsisFamily
