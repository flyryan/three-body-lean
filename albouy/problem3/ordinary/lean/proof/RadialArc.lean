import RadialMixed

/-! A relation on one time interval is measured on its invariant
algebraic hull. The rates are physical time derivatives divided by two. -/
namespace Three.RealPhase.Data.Radial
noncomputable section
open Three.Radial MvPolynomial Restriction Trace Filter Topology

variable {m : Data} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {h : ℝ} {ℓ : V ℝ}
  (c : m.CartesianMotion I p v) (j : s∈I)
include c j

theorem derivative (e) :
    HasDerivAt (fun t => dist (p t).pair e ^ 2) (2*radial (p s,v s) e) s := by
  have a := c.project.chain j (side e)
  rw [time,map_mul,map_ofNat,show observe ((p s).pair,(v s).pair) (rate e)=_ from
    rate_read (Trace.valid c _ (holds j)) e] at a
  apply a.congr_of_eventuallyEq
  have k : ∀ᶠ t in 𝓝 s, t∈I := c.op.mem_nhds j
  exact k.mono fun t i => (side_read (Trace.valid c _ (holds i)) e).symm

theorem arc_zero (z : m.angular (p s) (v s)=0) (e) :
    Relation (four e) (Trace.arc I p v) ↔ 8≤(cartEquations (Trace.arc I p v)).height := by
  let h := m.energy (p s) (v s)
  have a : (p s,v s)∈m.shell h 0 := ⟨Trace.valid c _ (holds j),rfl,z⟩
  have y := Trace.level a
  rw [four_iff ((contains_arc c j).trans y),exact_ideal c j,←Trace.equations a.1,
    ←four_iff y,zero y (persistent m _),Shape.zero_seed a,(same_equations c j).1]

theorem arc_nonzero (z : m.angular (p s) (v s)≠0) :
    Relation six (Trace.arc I p v) ↔ 6≤(cartEquations (Trace.arc I p v)).height := by
  have a : (p s,v s)∈m.shell (m.energy (p s) (v s)) (m.angular (p s) (v s)) :=
    ⟨Trace.valid c _ (holds j),rfl,rfl⟩
  have y := Trace.level a
  rw [six_iff ((contains_arc c j).trans y),exact_ideal c j,←Trace.equations a.1,
    ←six_iff y,nonzero_level y z (persistent m _),(same_equations c j).1]

#print axioms derivative
#print axioms arc_zero
#print axioms arc_nonzero
end
end Three.RealPhase.Data.Radial
