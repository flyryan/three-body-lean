import RayFormsFinal

/-! Every set algebraic separately at each energy is algebraic on each joint level. -/
namespace Three.LineCatalog
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler Axial LineOrbit
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {b r : Snapshot} {S : Set Snapshot}


def algebraicSlices (m : Data) (S : Set Snapshot) :=
  ∀ h ℓ, m.algebraicOnEnergy h (S ∩ m.shell h ℓ)

theorem slices (z : LineComplete.sliced m S) : algebraicSlices m S := by
  intro h ℓ
  obtain ⟨n,f,w⟩ := z h
  have s : S ∩ m.shell h ℓ ⊆ m.shell h ℓ := Set.inter_subset_right
  have a : ∀ r∈S ∩ m.shell h ℓ, m.Valid r := fun _ i => i.2.1
  have e : ∀ r∈S ∩ m.shell h ℓ, m.energy r.1 r.2=h := fun _ i => i.2.2.1
  apply ApsisBlocks.algebraic s
  intro b v d
  have k := (Frame.level_zero v).mp ((level_below s).trans d)
  have o := (ordinary_iff a e v k.2.1).mpr
    ⟨b.1.admissible.mpr v.1,fun _ u => d u⟩
  refine ⟨?_,k⟩
  have g : ∀ i, f i ∈ cartEquations (S ∩ m.shell h ℓ) :=
    fun i => cart_iff.mpr fun _ c => ((w _ (a _ c)).mp ⟨c.1,e _ c⟩).2 i
  exact ((w b v).mpr ⟨k.2.1,fun j => o _ (g j)⟩).1

theorem persists (p : m.Persists S) : m.Persists (S ∩ m.shell h ℓ) := by
  intro I q v c s t i j k
  exact ⟨p c i j k.1,level k.2 (contains_arc c i (holds j))⟩

end
end Three.LineCatalog
