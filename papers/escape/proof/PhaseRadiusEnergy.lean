import PhaseRadiusForce

/-! A tangent midpoint cannot have kinetic energy left over beyond the angular cost. -/
namespace Three.PhaseRadius
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow PhaseSpread PhaseMinimum
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ}


lemma kinetic (w : twin m t=Jacobi.opposite m (Axial.right t))
    (n : ¬Active t r) : speed m t true r=twin m t*(B t r.2.pair ⋆₃ B t r.2.pair)/4 := by
  have a:=not_ne_iff.mp (not_or.mp n).2
  change (1/2:ℝ)*(mu m t true*(Axial.H t r.2.pair ⋆₃ Axial.H t r.2.pair)+
    mu m t false*(B t r.2.pair ⋆₃ B t r.2.pair))=_
  rw [a,zero_dot,PhaseKinetic.base w]
  ring

lemma total (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (i : r∈SpinRates.states m h ℓ t true e) (n : ¬Active t r) :
    h=speed m t true r-PhasePotential.sum m t/RealPhase.dist r.1.pair t := by
  obtain ⟨_,_,_,_,_,s⟩:=PhaseLift.physical l w i
  rw [←(PhasePotential.fixed_iff t _).mpr (not_ne_iff.mp (not_or.mp n).1),←add_div] at s
  unfold PhasePotential.sum
  linarith only [s]

lemma cost (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (i : r∈SpinRates.states m h ℓ t true e) (n : ¬Active t r)
    (z : B t r.1.pair ⋆₃ B t r.2.pair=0) :
    toll m t true ℓ=speed m t true r*(RealPhase.dist r.1.pair t)^2 := by
  have d : B t r.1.pair ×₃ B t r.2.pair=turn m t true ℓ:=(PhaseWhole.subset l w i).2.2
  have a : mu m t false • (B t r.1.pair ×₃ B t r.2.pair)=ℓ := by
    rw [d];exact scales m t true ℓ
  have p : 0<twin m t:=Axial.positive _ _
  rw [kinetic w n,toll,←a,mul_dot,dot_mul,cross_sq,z,←base_sq t r.1.pair]
  simp only [Bool.not_true,PhaseKinetic.base w]
  field_simp
  ring

end
end Three.PhaseRadius
