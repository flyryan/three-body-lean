import LineCompleteSlice

/-! Test a whole set by applying one of the two explicit rules at each of its states. -/
namespace Three.LineComplete
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler Axial LineShape LineLaunch LineOrbit
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


def covered (m : Data) (S : Set Snapshot) :=
  ∀ r∈S, permitted m r ∧ family m r ⊆ S

theorem necessary (a : ∀ r∈S, m.Valid r) (z : sliced m S)
    (l : Straight S) (u : m.Persists S) : covered m S := by
  intro r i
  obtain ⟨⟨J,q,w,j,k,c⟩,d⟩ := LineAll.decide_line (a r i)
  have t : (q 0,w 0)∈S := by rwa [k]
  have e : ∀ x∈J, (q x,w x)∈S := fun _ h => u c j h t
  have v : permitted m r := (d c j k).1.mp (fun _ h => l _ (e _ h))
  refine ⟨v,?_⟩
  rw [←identified (a r i) v,←k]
  apply saturates z c j
  rintro _ ⟨x,h,rfl⟩
  exact e x h

theorem sufficient (a : ∀ r∈S, m.Valid r) (z : covered m S) :
    Straight S ∧ m.Persists S := by
  constructor
  · intro r i
    obtain ⟨⟨J,q,w,j,k,c⟩,d⟩ := LineAll.decide_line (a r i)
    rw [←k]
    exact (d c j k).1.mpr (z _ i).1 0 j
  intro I p v c s t i j k
  obtain ⟨r,h⟩ := z _ k
  rw [←identified (a _ k) r] at h
  exact h (contains_arc c i (holds j))

end
end Three.LineComplete
