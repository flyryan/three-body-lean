import PhaseRimFinal

/-! Every transverse heading occurs at a tangent midpoint on the boundary. -/
namespace Three.PhaseCompass
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow PhaseSpread PhaseRim ApsisEnergy
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ} {d J : ℝ}


theorem choose (l : ℓ≠0) (g : boundaryCase m t ℓ h) (e : V ℝ)
    (a : X ⋆₃ X=1) (u : ℓ ⋆₃ X=0) :
    ∃ r, tangent m t ℓ e r ∧ B t r.1.pair=separation m t ℓ • X := by
  have k:0<separation m t ℓ:=turn_pos (toll_pos _ _ _ l) g
  let D:=separation m t ℓ • X
  let P:=PhaseOrbitBase.make m t D 0
  obtain ⟨b,z⟩:=PhaseOrbitBase.made m t D 0
  have y:D≠0:=smul_ne_zero k.ne' (SpinTurn.unit_ne a)
  have o:Layout m t true ℓ e P:=by
    refine ⟨PhaseOrbitBase.regular m t y (dot_zero _),m.body_centered _,⟨?_,?_⟩,by simp⟩
    · change Axial.H t (PhaseOrbitBase.make m t D 0).pair ×₃ ℓ=0
      rw [z,zero_cross]
    change ℓ ⋆₃ B t (PhaseOrbitBase.make m t D 0).pair=0
    rw [b,dot_mul,u,mul_zero]
  exact ⟨(P,rate m t true ℓ (B t P.pair) 0 0),
    ⟨o,PhaseOrbitBase.distance a k b,z,rfl⟩,b⟩

def level (m : Data) (t : Edge) (ℓ : V ℝ) (h : ℝ) :=
  locus m (PhaseExclusion.middle t) h ℓ

lemma euler (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (g : boundaryCase m t ℓ h) (a : tangent m t ℓ e r) :
    r∈level m t ℓ (PhaseRim.energy m t ℓ h) :=
  ⟨(at_energy l w g a).1,PhaseCritical.similar w (PhaseRim.middle a).1⟩

lemma plane {q : ℝ} (a : r∈locus m q h ℓ) : ℓ ⋆₃ apsis m q r=0 := by
  have b:=ApsisEnergy.plane a
  rw [Ruler.spin,mul_dot,mul_dot] at b
  exact (mul_eq_zero.mp ((mul_eq_zero.mp b).resolve_left
    (inv_ne_zero (weight_pos _ _).ne'))).resolve_left m.mass_pos.ne'

end
end Three.PhaseCompass
