import LineAllLine

/-! An exhaustive initial-data decision at every positive mass triple, including all energies. -/
namespace Three.LineAll
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler Axial LineShape LineOrbit Filter Topology
variable {m : Data} {h : ℝ} {r b : Snapshot} {I : Set ℝ} {p v : ℝ → Triple} {s t : ℝ} {ℓ : V ℝ}


open LineLaunch

theorem decide_line (a : m.Valid r) :
    (∃ J q w, (0:ℝ) ∈ J ∧ (q 0,w 0)=r ∧ m.CartesianMotion J q w) ∧
    ∀ {I p v s}, m.CartesianMotion I p v → s∈I → (p s,v s)=r →
      ((∀ t∈I, area (p t,v t)=0) ↔ LineLaunch.test m r ∨ AlongLine r) ∧
      (SingleShape (arc I p v) ↔ LineLaunch.test m r) ∧
      (¬LineLaunch.test m r → AlongLine r →
        m.angular r.1 r.2=0 ∧ hull m r=chamber m (m.energy r.1 r.2) r ∧
        cartEquations (arc I p v)=cartEquations (chamber m (m.energy r.1 r.2) r) ∧
        equationsOf (arc I p v)=equationsOf (chamber m (m.energy r.1 r.2) r) ∧
        ¬algebraicRates (arc I p v)) := by
  obtain ⟨J,q,w,i,d,e,k⟩ := m.local_existence a
  refine ⟨⟨J,q,w,i,Prod.ext d e,k⟩,?_⟩
  intro I p v s c y z
  subst r
  exact ⟨collinear c y,(on_motion c y).symm,fun b u => LineAll.changes c y u rfl b⟩

end
end Three.LineAll
