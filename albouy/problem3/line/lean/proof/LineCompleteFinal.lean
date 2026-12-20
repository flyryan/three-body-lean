import LineCompleteCoverage

/-! An initial-data criterion for preservation of any relatively algebraic collinear set. -/
namespace Three.LineComplete
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler Axial LineShape LineLaunch LineOrbit
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


theorem classify (a : ∀ r∈S, m.Valid r) (z : sliced m S) :
    Straight S ∧ m.Persists S ↔ covered m S :=
  ⟨fun v => necessary a z v.1 v.2,sufficient a⟩

theorem cartesian (a : ∀ r∈S, m.Valid r) (z : polynomial m S) :
    Straight S ∧ m.Persists S ↔ covered m S := classify a z.sliced

theorem energy (a : ∀ r∈S, m.Valid r) (z : m.algebraicOnEnergy h S) :
    Straight S ∧ m.Persists S ↔ covered m S := classify a (one_level z)

theorem orbit (a : m.CartesianMotion I p v) (i : s∈I) :
    let r := (p s,v s)
    (Straight (arc I p v) ↔ permitted m r) ∧
    (permitted m r → (arc I p v ⊆ family m r) ∧
      cartEquations (arc I p v)=cartEquations (family m r) ∧
      equationsOf (arc I p v)=equationsOf (family m r)) := by
  dsimp only
  constructor
  · rw [permitted,←LineAll.collinear a i]
    constructor
    · exact fun z _ j => z _ (holds j)
    rintro d _ ⟨t,y,rfl⟩
    exact d t y
  intro u
  have b := valid a _ (holds i)
  rw [←identified b u,exact_ideal a i,equations b]
  exact ⟨contains_arc a i,(same_equations a i).1,rfl⟩

end
end Three.LineComplete
