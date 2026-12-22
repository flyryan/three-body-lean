import PhaseCompassHeading

/-! Varying the heading supplies all possible apsidal readings at the extra energy. -/
namespace Three.PhaseCompass
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow PhaseSpread PhaseRim ApsisEnergy
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ} {d J : ℝ}


lemma direction (v : V ℝ) (z : v ⋆₃ v=c*c) (u : ℓ ⋆₃ v=0) :
    ∃ X, X ⋆₃ X=1 ∧ ℓ ⋆₃ X=0 ∧ c • X=v := by
  by_cases n:c=0
  · obtain ⟨X,a,b⟩:=PhaseOrbitBase.unit_perp ℓ
    have h:v=0:=by
      by_contra o
      rw [n,zero_mul] at z
      exact (Umbilic.pos o).ne z.symm
    exact ⟨X,a,b,by rw [n,h,zero_smul]⟩
  refine ⟨c⁻¹ • v,?_,?_,smul_inv_smul₀ n _⟩
  · rw [mul_dot,dot_mul,z,inv_mul_cancel_left₀ n,inv_mul_cancel₀ n]
  rw [dot_mul,u,mul_zero]

theorem hit (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (g : boundaryCase m t ℓ h) (e : V ℝ)
    (y : b∈level m t ℓ (PhaseRim.energy m t ℓ h)) :
    ∃ r,tangent m t ℓ e r ∧ b∈hull m r := by
  obtain ⟨U,one,perm⟩:=PhaseOrbitBase.unit_perp ℓ
  obtain ⟨r,a,d⟩:=choose l g e one perm
  have z:=euler l w g a
  let q:=PhaseExclusion.middle t
  let c:=factor m t ℓ (PhaseRim.energy m t ℓ h)
  have norm:apsis m q b ⋆₃ apsis m q b=c*c:=by
    rw [(ApsisEnergy.circle y).trans (ApsisEnergy.circle z).symm,heading a z d,
      mul_dot,dot_mul,one,mul_one]
  obtain ⟨X,s,u,v⟩:=direction _ norm (plane y)
  obtain ⟨p,tan,f⟩:=choose l g e s u
  have i:=euler l w g tan
  exact ⟨p,tan,(ApsisEnergy.same i).mpr ⟨y,v.symm.trans (heading tan i f).symm⟩⟩

end
end Three.PhaseCompass
