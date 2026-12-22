import PhaseResolveBudget

/-! A real root has a complete signed representation. Its center of mass is immaterial to the relative tests. -/
namespace Three.PhaseResolve
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ}

def Model (m : Data) (h : ℝ) (t : Edge) (j : Bool) (ℓ e : V ℝ) (r : Snapshot) :=
  ∃ X Y A D R α β, Basis j ℓ e X Y ∧ A≠0 ∧ R≠0 ∧ width j A D≠0 ∧
    R^2=A^2+D^2 ∧ α^2=budget m h t j ℓ A D R β ∧
    cartVars r=cartVars (start m t j ℓ X Y A D α β)

theorem model (l : ℓ≠0) (d : j=false → PhaseAltitude.Direction ℓ e)
    (a : Test m h ℓ t j e r) : Model m h t j ℓ e r := by
  obtain ⟨f,A,R,q⟩:=(PhaseRoots.lifts l d).mp a
  obtain ⟨X,Y,D,b,p,s,i⟩:=axes l d f q
  obtain ⟨α,β,z⟩:=SpinRates.split l f.1.2.1 f.2 (turns m t j l)
  rw [i,rotating] at z
  have y:r.2.pair=(rate m t j ℓ (width j A D • Y) α β).pair:=by
    rw [PhaseRates.rate,body_pair,←z]
  refine ⟨X,Y,A,D,R,α,β,b,q.1,q.2.1,p,s,(budget_iff l b p y).mp q.2.2.2.2.2,?_⟩
  rw [cartVars,i,y]
  rfl

end
end Three.PhaseResolve
