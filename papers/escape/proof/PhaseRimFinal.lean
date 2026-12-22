import PhaseRimLayout

/-! Every extra zero on the boundary is one of the special tangent midpoint states. -/
namespace Three.PhaseRim
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow PhaseSpread PhaseMinimum
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ} {d J : ℝ}


lemma extra_sign (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (g : boundaryCase m t ℓ h) (v : m.Valid r) (i : Oriented m t true ℓ r)
    (z : Lengths m h t true e r (-(separation m t ℓ)) (separation m t ℓ)) :
    tangent m t ℓ e r := by
  have p:0<separation m t ℓ:=turn_pos (toll_pos _ _ _ l) g
  have k:=PhasePrice.energy l w v i z
  rw [PhasePrice.actual,abs_neg,abs_of_pos p,div_neg] at k
  have f: m.energy r.1 r.2=energy m t ℓ h:=by
    change _=h-2*core m t/separation m t ℓ
    rw [mul_div_assoc]
    linarith only [k]
  have b:=PhaseSpread.rebearing (PhasePrice.member l w v i f) e
  have u:=(positions (j:=true) (P:=r.1) (e:=e) (h:=energy m t ℓ h) l w).mp ⟨r.2,b⟩
  obtain ⟨x,y⟩:=PhasePrice.sizes z
  rw [abs_neg,abs_of_pos p] at x
  rw [abs_of_pos p] at y
  have o:=(PhasePotential.fixed_iff _ _).mp (x.trans y.symm)
  exact ⟨u.1,x,o,(PhaseBarrier.boundary (U:=r.2) l w u.1 (tight l w g u.1 x o)).mp b⟩

theorem zero_iff (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (g : boundaryCase m t ℓ h) (a : Live m h ℓ t true e) (v : m.Valid r) :
    ordinaryZeros (SpinRates.states m h ℓ t true e) r ↔
      r∈SpinRates.states m h ℓ t true e ∨ tangent m t ℓ e r := by
  constructor
  · intro z
    obtain ⟨i,A,R,b⟩:=(PhaseRoots.lifts l (by simp)).mp (PhaseLift.necessary l w z)
    have p:=PhaseWindow.inverse.mp (PhasePrice.pay l w v i b)
    rcases PhaseCut.signs (flank_pos _ _) (toll_pos _ _ _ l) p (PhaseCut.margin g)
      with ⟨x,y⟩|⟨_,x,y,_⟩
    · have d:=(PhasePrice.upper l w v i b).2.mpr ⟨inv_pos.mp x,inv_pos.mp y⟩
      exact Or.inl (PhaseSpread.rebearing (PhasePrice.member l w v i d) e)
    have u:=congrArg Inv.inv x
    have f:=congrArg Inv.inv y
    rw [inv_inv,inv_neg,reciprocal] at u
    rw [inv_inv,reciprocal] at f
    rw [u,f] at b
    exact Or.inr (extra_sign l w g v i b)
  exact fun y=>y.elim (fun d _ f=>f r d) (contributes l w g a)

end
end Three.PhaseRim
