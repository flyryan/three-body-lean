import PhaseMinimalClass

/-! Exactly when does one of the aligned families admit no proper nonempty algebraic subfamily? -/
namespace Three.PhaseMinimal
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseMinimum 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}

theorem exists_smaller (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (g : threshold m t ℓ<h) (e : V ℝ) :
    ∃ T:Set Snapshot, T ⊂ SpinRates.states m h ℓ t true e ∧ T.Nonempty ∧ m.Persists T ∧
      m.algebraicOnEnergy h T ∧ (cartEquations T).IsPrime := by
  obtain ⟨P,U,F,_,_,a,_,_,k⟩:=PhaseOrbitBase.simultaneous l w g e
  have c:=((launches l w).mp a).1
  obtain ⟨_,_,b,d⟩:=k 0
  rw [d] at b
  exact ⟨_,b,⟨_,Trace.seed c.1⟩,Trace.persistent _ _,Trace.closed c,cart_prime c⟩

theorem decide (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t)) :
    minimal m h (SpinRates.states m h ℓ t j e) ↔
      (j=false ∧ PhaseAltitude.Direction ℓ e) ∨ (j=true ∧ h=threshold m t ℓ) := by
  constructor
  · rintro ⟨n,_,_,k⟩
    cases j
    · exact .inl ⟨rfl,(PhaseAltitude.nonempty l w).mp n⟩
    refine .inr ⟨rfl,(((PhaseOrbitBase.nonempty l w).mp n).eq_or_lt.resolve_right
      (fun d=>?_)).symm⟩
    obtain ⟨T,t,a,b,c,_⟩:=exists_smaller l w d e
    exact t.ne (k T t.1 a b c)
  intro y
  have n : (SpinRates.states m h ℓ t j e).Nonempty:=by
    rcases y with ⟨rfl,d⟩|⟨rfl,rfl⟩
    · exact (PhaseAltitude.nonempty l w).mpr d
    exact (PhaseOrbitBase.nonempty l w).mpr le_rfl
  obtain ⟨a,b,_⟩:=prime l w n
  refine ⟨n,a,b,?_⟩
  intro T k g p d
  apply Set.Subset.antisymm k
  by_contra f
  obtain ⟨u,z,_⟩:=proper l w ⟨k,f⟩ g p d
  rcases y with ⟨v,_⟩|⟨_,v⟩
  · exact Bool.false_ne_true (v.symm.trans u)
  exact z.ne v.symm

end
end Three.PhaseMinimal
