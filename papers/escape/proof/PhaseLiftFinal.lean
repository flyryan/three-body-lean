import PhaseLiftLengths

/-! Polynomial equations retained after dropping every physical filter, including the energy. -/
namespace Three.PhaseLift
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {F G : Snapshot → ℝ} {D W : Snapshot → V ℝ}

def Test (m : Data) (h : ℝ) (ℓ : V ℝ) (t : Edge) (j : Bool) (e : V ℝ) (r : Snapshot) :=
  Oriented m t j ℓ r ∧ law m h t j e r=0

theorem necessary (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : ordinaryZeros (SpinRates.states m h ℓ t j e) r) :
    Test m h ℓ t j e r :=
  ⟨retains l w a,(polynomial m h t j e).transfer a
    (fun _ i=>(physical l w i).law_zero)⟩

theorem ordinary (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (c : m.CartesianMotion I p v) (i : s∈I)
    (d : (p s,v s)∈SpinRates.states m h ℓ t j e) (n : PhaseRegion.Active t (p s,v s))
    (a : ordinaryZeros (arc I p v) r) : Test m h ℓ t j e r := by
  apply necessary l w
  rw [ordinaryZeros] at a ⊢
  rwa [←(PhaseRegion.ordinary l w c i d n).2.1]

end
end Three.PhaseLift
