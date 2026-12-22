import PhaseCriticalFinal

/-! Each nonempty oriented family is algebraic on its energy and prime. Proper preserved subsets can only use the midpoint. -/
namespace Three.PhaseMinimal
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseMinimum 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}

def minimal (m : Data) (h : ℝ) (S : Set Snapshot) :=
  S.Nonempty ∧ m.Persists S ∧ m.algebraicOnEnergy h S ∧
    ∀ T:Set Snapshot, T ⊆ S → T.Nonempty → m.Persists T →
      m.algebraicOnEnergy h T → T=S

theorem prime (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (u : (SpinRates.states m h ℓ t j e).Nonempty) :
    let S:=SpinRates.states m h ℓ t j e
    m.Persists S ∧ m.algebraicOnEnergy h S ∧ (cartEquations S).IsPrime := by
  dsimp only
  by_cases a : PhaseRegion.Live m h ℓ t j e
  · obtain ⟨_,p,d,k,_⟩:=PhaseRegion.geometry l w a
    exact ⟨p,d,k⟩
  cases j
  · exact (a ((PhaseAltitude.live l w).mpr ((PhaseAltitude.nonempty l w).mp u))).elim
  have g:=((PhaseOrbitBase.nonempty l w).mp u).eq_or_lt.resolve_right
    (fun d=>a ((PhaseOrbitBase.live l w).mpr d))
  subst h
  obtain ⟨_,p,d,k,_⟩:=PhaseCritical.closed l w e
  exact ⟨p,d,k⟩

theorem proper (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (i : S ⊂ SpinRates.states m h ℓ t j e) (n : S.Nonempty)
    (p : m.Persists S) (a : m.algebraicOnEnergy h S) :
    j=true ∧ threshold m t ℓ<h ∧ ∀ r∈S,¬PhaseRegion.Active t r ∧ LineLaunch.test m r := by
  have b : S ⊆ m.shell h ℓ:=fun _ k=>(i.1 k).1
  have c : ∀ r∈S,¬PhaseRegion.Active t r:=by
    intro r k d
    have g:=Trace.smallest b a p k
    rw [PhaseRegion.full l w (i.1 k) d] at g
    exact i.2 g
  obtain ⟨r,k⟩:=n
  have f:=(PhaseRegion.inactive l w (i.1 k) (c r k)).1
  subst j
  refine ⟨rfl,?_,fun q d=>⟨c q d,(PhaseRegion.inactive l w (i.1 d) (c q d)).2⟩⟩
  apply lt_of_le_of_ne (necessary l w (i.1 k))
  intro z
  subst h
  have g:=Trace.smallest b a p k
  rw [PhaseCritical.identified l w (i.1 k)] at g
  exact i.2 g

end
end Three.PhaseMinimal
