import PhaseCriticalRead

/-! Every launch on the threshold circle has the same algebraic orbit. -/
namespace Three.PhaseCritical
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseMinimum 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}

theorem identified (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (i : r∈SpinRates.states m (threshold m t ℓ) ℓ t true e) :
    hull m r=SpinRates.states m (threshold m t ℓ) ℓ t true e := by
  refine Set.Subset.antisymm (PhaseRegion.includes l w i) ?_
  have a:=similar w (PhaseMinimum.euler l w i).1
  rw [LineFiber.states i.1.1 a]
  intro b z
  have d:=similar w (PhaseMinimum.euler l w z).1
  have q:=readings l w i
  have p:=readings l w z
  exact ⟨z.1.1,d,(d.spin z.1).trans (a.spin i.1).symm,
    p.1.trans q.1.symm,p.2.trans q.2.symm⟩

theorem ordinary (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (c : m.CartesianMotion I p v) (i : s∈I)
    (d : (p s,v s)∈SpinRates.states m (threshold m t ℓ) ℓ t true e) :
    let A:=arc I p v
    let S:=SpinRates.states m (threshold m t ℓ) ℓ t true e
    A⊆S ∧ cartEquations A=cartEquations S ∧ positionEquations A=positionEquations S := by
  dsimp only
  rw [←identified l w d]
  exact ⟨contains_arc c i,same_equations c i⟩

theorem closed (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t)) (e : V ℝ) :
    let S:=SpinRates.states m (threshold m t ℓ) ℓ t true e
    S.Nonempty ∧ m.Persists S ∧ m.algebraicOnEnergy (threshold m t ℓ) S ∧
      (cartEquations S).IsPrime ∧ ∀ r∈S,LineLaunch.test m r := by
  dsimp only
  obtain ⟨r,i⟩:=(PhaseOrbitBase.nonempty (e:=e) l w).mpr le_rfl
  refine ⟨⟨r,i⟩,PhaseRegion.stays l w _ _ _,?_,?_,fun _ z=>(PhaseMinimum.euler l w z).2⟩
  · rw [←identified l w i]; exact Trace.closed i.1
  rw [←identified l w i]; exact cart_prime i.1

end
end Three.PhaseCritical
