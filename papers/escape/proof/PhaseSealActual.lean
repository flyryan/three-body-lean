import PhaseSpreadFinal

/-! On a sealed level every valid real zero has the physical signs and energy. -/
namespace Three.PhaseSeal
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow PhaseSpread 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ}


theorem actual (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (g : sealed (core m t) (flank m t) (toll m t true ℓ) h)
    (v : m.Valid r) (a : ordinaryZeros (SpinRates.states m h ℓ t true e) r) :
    r∈SpinRates.states m h ℓ t true e := by
  obtain ⟨p,A,R,b⟩:=(PhaseRoots.lifts l (by simp)).mp (PhaseLift.necessary l w a)
  have u:=PhaseWindow.inverse.mp (PhasePrice.pay l w v p b)
  obtain ⟨x,y⟩:=PhaseCut.positive (flank_pos m t) (toll_pos m t true l) u g
  have k: m.energy r.1 r.2=h:= (PhasePrice.upper l w v p b).2.mpr
    ⟨inv_pos.mp x,inv_pos.mp y⟩
  exact rebearing (PhasePrice.member l w v p k) _

theorem must (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (o : Live m h ℓ t true e)
    (a : LineComplete.polynomial m (SpinRates.states m h ℓ t true e)) :
    sealed (core m t) (flank m t) (toll m t true ℓ) h := by
  apply (PhaseCut.condition (core_pos _ _) (flank_pos _ _) (toll_pos _ _ _ l)).mp
  intro x y g
  have b:PhasePrice.Pay true (core m t) (flank m t) (toll m t true ℓ) h x⁻¹ y⁻¹:=by
    rw [PhaseWindow.inverse,inv_inv,inv_inv]
    exact g
  obtain ⟨r,i,v,u,_⟩:=PhaseAttain.realize l w o b
  have d:∀ r∈SpinRates.states m h ℓ t true e,m.Valid r:=fun _ c=>c.1.1
  have p:=(equations d).mp a r i.1.1 v
  have z:=(PhasePrice.upper l w i.1.1 (PhaseWhole.subset l w p).2 u).2.mp p.1.2.1
  exact ⟨inv_pos.mp z.1,inv_pos.mp z.2⟩

theorem exact_level (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : Live m h ℓ t true e) :
    LineComplete.polynomial m (SpinRates.states m h ℓ t true e) ↔
      sealed (core m t) (flank m t) (toll m t true ℓ) h := by
  refine ⟨must l w a,fun g=>?_⟩
  have v:∀ r∈SpinRates.states m h ℓ t true e,m.Valid r:=fun _ b=>b.1.1
  exact (equations v).mpr fun _ i o=>actual l w g i o

end
end Three.PhaseSeal
