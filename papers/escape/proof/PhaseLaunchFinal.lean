import PhaseLaunchGeometry

/-! Every positive lift with the indicated two rates gives the prescribed physical energy and angular vector. -/
namespace Three.PhaseLaunch
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ}

theorem launch (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (d : Basis j ℓ e X Y) (p : 0<A) (v : 0<R) (s : R^2=A^2+D^2) (n : width j A D≠0)
    (y : α^2=budget m h t j ℓ A D R β) :
    PhaseResolve.start m t j ℓ X Y A D α β ∈ SpinRates.states m h ℓ t j e := by
  let P:=site m t j X Y A D
  let U:=PhaseRates.rate m t j ℓ (width j A D • Y) α β
  obtain ⟨k,f⟩:=layout m t l d p D
  have g:span t P.pair=R:=(sq_eq_sq₀ (s_nn _ _) v.le).mp (by
    rw [span_sq,s]
    exact congrArg₂ (·+·) (squares m t d A D).1 (squares m t d A D).2)
  have hU:m.Centered U:=m.body_centered _
  have z:=(budget_iff (r:=(P,U)) (α:=α) (β:=β) (R:=R) (m:=m) (h:=h)
    (t:=t) l d n rfl).mpr y
  rw [speed_eq w j hU] at z
  have o:ℓ ⋆₃ (width j A D • Y)=0:=by rw [dot_mul,d.2.2.1,mul_zero]
  have a:m.angular P U=ℓ:=by
    have b:=PhaseRates.reconstruct l w k
      (by rw [rotating];exact smul_ne_zero n (SpinTurn.unit_ne d.2.1)) α β
    dsimp only at b
    rw [rotating] at b
    exact b
  refine ⟨⟨⟨k.1,k.2.1,hU⟩,?_,a⟩,⟨k.2.2.1,PhaseRates.aligns m t j α β o⟩,k.2.2.2⟩
  change m.energy P U=h
  have i:=PhasePotential.value w (P:=P) k.2.1 (perp l k.2.2.1)
  change RealPhase.dist P.pair t=A at f
  rw [Data.energy,i,f,g]
  change m.kinetic U-h=_ at z
  linarith only [z]

end
end Three.PhaseLaunch
