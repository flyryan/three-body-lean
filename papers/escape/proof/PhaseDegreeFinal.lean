import PhaseDegreeRoots

/-! The two signed square roots come from genuine aligned physical launches. -/
namespace Three.PhaseDegree
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ}


lemma affordable (l : ℓ≠0) (m : Data) (t : Edge) (j : Bool) (A D R β : ℝ) :
    StrictMono (fun k=>budget m k t j ℓ A D R β) := by
  intro x y g
  dsimp only [budget]
  apply (div_lt_div_iff_of_pos_right (coefficient m t j l)).mpr
  linarith only [g]

lemma axial (m : Data) (t : Edge) (A D β : ℝ) (d : Basis j ℓ e X Y) :
    Affine (fun a=>cartVars (PhaseResolve.start m t j ℓ X Y A D a β)) := by
  rintro (i|i)
  · let W:=width j A D
    refine ⟨((β*W) • Stretch.slide t (!j) Y+
       ((W^2)⁻¹*W) • Stretch.slide t (!j) (turn m t j ℓ ×₃ Y)) i,
       Stretch.slide t j ℓ i,fun s=>?_⟩
    change (PhaseRates.rate m t j ℓ (W • Y) s β).pair i=_
    rw [PhaseExtend.vector m t j ℓ d.2.1, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_comm (s * _),mul_comm s]
  exact ⟨(site m t j X Y A D).pair i,0,fun s=>by rw [zero_mul,add_zero];rfl⟩

theorem launch {L : Finset ℝ} {F : CartesianRing}
    (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t)) (d : Basis j ℓ e X Y)
    (x : 0<A) (y : 0<R) (r : R^2=A^2+D^2) (q : width j A D ≠0)
    (b : ∀ k∈L, 0<budget m k t j ℓ A D R β)
    (n : F.totalDegree<L.card*2)
    (f : ∀ k∈L,F∈cartEquations (SpinRates.states m k ℓ t j e)) (a : ℝ) :
    MvPolynomial.eval (cartVars (PhaseResolve.start m t j ℓ X Y A D a β)) F=0 := by
  exact interpolate (axial m t A D β d) b (affordable l m t j A D R β).injective
    (fun k i _ p=>f k i _ (PhaseLaunch.launch l w d x y r q p)) n a

end
end Three.PhaseDegree
