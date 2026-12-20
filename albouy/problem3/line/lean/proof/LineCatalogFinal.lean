import LineCatalogDescription
import LineCheckCentered
import LineCheckOutward

/-! Classification with no shared level assumption, plus an exact test that excludes dropping algebraicity. -/
namespace Three.LineCatalog
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler Axial LineOrbit
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {b r : Snapshot} {S : Set Snapshot}


theorem pointwise (a : ∀ r∈S, m.Valid r) (z : algebraicSlices m S) :
    Straight S ∧ m.Persists S ↔ LineComplete.covered m S := by
  refine ⟨?_,LineComplete.sufficient a⟩
  rintro ⟨s,p⟩ r i
  have v : r∈S ∩ m.shell (m.energy r.1 r.2) (m.angular r.1 r.2) := ⟨i,a r i,rfl,rfl⟩
  have c := (LineComplete.energy (S:=S ∩ m.shell (m.energy r.1 r.2) (m.angular r.1 r.2))
      (fun _ j => a _ j.1) (z _ _)).mp
    ⟨fun _ j => s _ j.1,persists p⟩ r v
  exact ⟨c.1,fun _ j => (c.2 j).1⟩

theorem cartesian (a : ∀ r∈S, m.Valid r) (z : LineComplete.polynomial m S) :
    Straight S ∧ m.Persists S ↔ described m S :=
  ⟨fun g => (classify a).mp ⟨slices z.sliced,g⟩,fun b => ((classify a).mpr b).2⟩

open IndependentOutward in
theorem control :
    Straight outgoing ∧ grav.Persists outgoing ∧
    ¬algebraicSlices grav outgoing ∧ ¬described grav outgoing := by
  obtain ⟨a,s,p,_,_,_,u,_⟩ := failure
  have f : ¬algebraicSlices grav outgoing :=
    fun z => u ((pointwise a z).mp ⟨s,p⟩)
  exact ⟨s,p,f,fun d => f ((classify a).mpr d).1⟩

end
end Three.LineCatalog
