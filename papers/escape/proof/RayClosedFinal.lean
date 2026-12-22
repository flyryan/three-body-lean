import RayClosedVelocity

/-! All directions passing the polynomial tests yield a relatively closed family of each specified signed order. -/
namespace Three.RayClosed
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler Axial LineOrbit ApsisEnergy ApsisBlocks
variable {m : Data} {h t : ℝ} {ℓ : V ℝ} {b r : Snapshot} {S T : Set Snapshot}
  {σ : Edge → ℝ} {n : ℕ} {f : Fin n → Restriction.R}


def rows (m : Data) (h : ℝ) (σ : Edge → ℝ) {n : ℕ} (f : Fin n → Restriction.R) :=
  {b | b∈m.shell h 0 ∧ Collinear.Test m h σ (fun u => Place.tests f u 0) b}

theorem ordered : determined m (rows m h σ f) := by
  intro b v d
  have a : rows m h σ f ⊆ m.shell h 0 := fun _ i => i.1
  have s : ∀ r∈rows m h σ f, m.Valid r := fun _ i => i.1.1
  have i := (Frame.level_zero v).mp ((level_below a).trans d)
  exact ⟨i,v,i.2.1,order d v s (fun _ j => j.2.order),
    tests d v s (fun _ j => j.2.line),rates d v s (fun _ j => j.2.rate)⟩

theorem closed : m.algebraicOnEnergy h (rows m h σ f) ∧
    m.algebraicOnEnergy h (ApsisRay.slice m t h (fun u => Place.tests f u 0)) :=
  ⟨algebraic (ℓ:=0) (fun _ i => i.1) ordered,
    algebraic (ℓ:=0) (fun _ i => i.1.1) radial⟩

end
end Three.RayClosed
