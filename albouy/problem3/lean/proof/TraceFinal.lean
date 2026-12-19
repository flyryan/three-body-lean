import TraceRates

/-! Statement in ordinary real Cartesian coordinates. Neither a
priori algebraicity of the arc nor any independence hypothesis is
required. The motion takes place on an open connected interval. -/
namespace Three.RealPhase.Data.Trace
noncomputable section
open Restriction
variable {m : Data} {I J : Set ℝ} {p v q w : ℝ → Triple} {s t : ℝ}

theorem same_state (c : m.CartesianMotion I p v) (j : s∈I)
    (b : m.CartesianMotion J q w) (k : t∈J) (e : (p s,v s)=(q t,w t)) :
    cartEquations (arc I p v)=cartEquations (arc J q w) ∧
    positionEquations (arc I p v)=positionEquations (arc J q w) := by
  rw [(same_equations c j).1,(same_equations c j).2,(same_equations b k).1,
    (same_equations b k).2,e]
  exact ⟨rfl,rfl⟩

theorem ordinary (c : m.CartesianMotion I p v) (b : I.Nonempty) :
    let S := arc I p v
    let P := cartEquations S
    P.IsPrime ∧ P.height≠5 ∧
    (∀ s∈I, m.angular (p s) (v s)=0 →
      onePlane S ∧ (P.height=6 ∨ 8≤P.height) ∧
      ((∀ t∈I, area (p t,v t)=0) → 9≤P.height)) ∧
    (∀ s∈I, m.angular (p s) (v s)≠0 →
      ((P=cartEquations (m.shell (m.energy (p s) (v s)) (m.angular (p s) (v s))) ∧
        P.height=4) ∨ 6≤P.height)) := by
  obtain ⟨s,j⟩ := b
  exact ⟨arc_prime c j,no_fifth c j,
    fun _ k l => ⟨(arc_zero c k l).1,(arc_zero c k l).2,arc_line c k l⟩,
    fun _ k => arc_nonzero c k⟩

end
end Three.RealPhase.Data.Trace
