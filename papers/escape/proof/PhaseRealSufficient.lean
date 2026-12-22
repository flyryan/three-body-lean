import PhaseExtendFinal

/-! All polynomial tests on a physical changing sector hold at every real signed solution. -/
namespace Three.PhaseReal
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ}

theorem sufficient (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : Live m h ℓ t j e) (f : PhaseLift.Test m h ℓ t j e r) :
    ordinaryZeros (SpinRates.states m h ℓ t j e) r := by
  have d:j=false → PhaseAltitude.Direction ℓ e:=by
    rintro rfl
    obtain ⟨b,i,_⟩:=a
    exact PhaseAltitude.direction i
  obtain ⟨X,Y,A,D,R,α,β,i,p,u,n,v,z,g⟩:=PhaseResolve.model l d f
  obtain ⟨x,y,o,b,c,gx,gy,go,gb⟩:=PhaseLink.link l (PhaseAnchor.available l w a) p u n v β
  have k:=PhaseExtend.endpoint (α:=α) l w c i (by rwa [gx,gy,go,gb])
  rw [gx,gy,gb] at k
  intro F hF
  rw [g]
  exact k F hF

end
end Three.PhaseReal
