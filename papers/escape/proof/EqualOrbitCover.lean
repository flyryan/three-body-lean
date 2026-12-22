import EqualOrbitLanding

/-! No common choice of energy, momentum or orientation is required for the family criterion. -/
namespace Three.EqualOrbit
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Ruler LineKepler
variable {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


theorem saturate (v : m.Valid r) (a : LineCatalog.algebraicSlices m S)
    (u : m.Persists S) (i : r∈S) : hull m r ⊆ S := by
  have b : r∈S ∩ m.shell (m.energy r.1 r.2) (m.angular r.1 r.2) := ⟨i,v,rfl,rfl⟩
  exact fun _ k=>(smallest Set.inter_subset_right (a _ _) (LineCatalog.persists u) b k).1

def covered (m : Data) (S : Set Snapshot) :=
  ∀ r∈S, IsoEqual.test r ∧ ∀ b, Target m r b → b∈S

theorem classify (v : ∀ r∈S,m.Valid r) (a : LineCatalog.algebraicSlices m S) :
    IsoSample.Equal S ∧ m.Persists S ↔ covered m S := by
  constructor
  · rintro ⟨b,u⟩ r i
    have z:=IsoEqual.necessary v (invariant_set v u) b i
    exact ⟨z,fun _ f=>saturate (v r i) a u i ((full (v r i) z).mpr f)⟩
  intro k
  refine ⟨fun r i=>(k r i).1.1,?_⟩
  intro I p q c s t i j y
  exact (k _ y).2 _ ((full (v _ y) (k _ y).1).mp (contains_arc c i (holds j)))

theorem cartesian (v : ∀ r∈S,m.Valid r) (a : LineComplete.polynomial m S) :
    IsoSample.Equal S ∧ m.Persists S ↔ covered m S := classify v (LineCatalog.slices a.sliced)

theorem energy_level (v : ∀ r∈S,m.Valid r) (a : m.algebraicOnEnergy h S) :
    IsoSample.Equal S ∧ m.Persists S ↔ covered m S :=
  classify v (LineCatalog.slices (LineComplete.one_level a))

end
end Three.EqualOrbit
