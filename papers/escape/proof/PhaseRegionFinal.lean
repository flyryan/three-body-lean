import PhaseRegionPersistence

/-! Every region with a changing seed is prime and has the asserted two heights. -/
namespace Three.PhaseRegion
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {e : V ℝ}


def Live (m : Data) (h : ℝ) (ℓ : V ℝ) (t : Edge) (j : Bool) (e : V ℝ) :=
  ∃ r∈SpinRates.states m h ℓ t j e, Active t r

theorem geometry (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : Live m h ℓ t j e) :
    let T:=SpinRates.states m h ℓ t j e
    (∃ r∈T,area r≠0) ∧ m.Persists T ∧ m.algebraicOnEnergy h T ∧
      (cartEquations T).IsPrime ∧ (cartEquations T).height=8 ∧
      (positionEquations T).height=3 := by
  dsimp only
  obtain ⟨r,d,n⟩:=a
  rw [←full l w d n]
  have k:=(PhaseStart.classify d.1).mpr
    (PhaseSector.good ((PhaseExclusion.criterion d.1 l w d.2.1).mpr n))
  have u:=persistent m r
  have p:=cart_prime d.1
  have c:=level d.1
  have g:=PhaseHeights.active c p u l k
  exact ⟨g,u,Trace.closed d.1,p,PhaseUpper.counts c p u g l k⟩

theorem live_iff (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t)) :
    Live m h ℓ t j e ↔ ∃ r∈SpinRates.states m h ℓ t j e, area r≠0 := by
  refine ⟨fun g=>(geometry l w g).1,?_⟩
  rintro ⟨r,d,n⟩
  exact ⟨r,d,.inl (Axial.both n t true)⟩

theorem ordinary (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (c : m.CartesianMotion I p v) (i : s∈I)
    (d : (p s,v s)∈SpinRates.states m h ℓ t j e) (n : Active t (p s,v s)) :
    let A:=arc I p v
    let S:=SpinRates.states m h ℓ t j e
    A⊆S ∧ cartEquations A=cartEquations S ∧ positionEquations A=positionEquations S := by
  dsimp only
  rw [←full l w d n]
  exact ⟨contains_arc c i,same_equations c i⟩

end
end Three.PhaseRegion
