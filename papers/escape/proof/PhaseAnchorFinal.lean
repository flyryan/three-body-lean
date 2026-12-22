import PhaseAnchorBudget

/-! The rotating altitude leaves a positive surplus at every energy, after choosing a short enough base. -/
namespace Three.PhaseAnchor
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseMinimum
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ}

theorem altitude (m : Data) (t : Edge) (l : ℓ≠0) (h : ℝ) :
    Available m h t false ℓ := by
  let J:=toll m t false ℓ
  let N:=J+|h|+1
  have q:0<N:=add_pos (add_pos_of_pos_of_nonneg (toll_pos m t false l)
    (abs_nonneg h)) zero_lt_one
  let A:=core m t/N
  have p:0<A:=div_pos (core_pos m t) q
  have u:0<A^2+(1:ℝ)^2:=add_pos (pow_pos p 2) (pow_pos one_pos 2)
  let R:=Real.sqrt (A^2+1^2)
  have v:0<R:=Real.sqrt_pos.mpr u
  refine ⟨A,1,R,p,v,Real.sq_sqrt u.le,one_ne_zero,surplus l ?_⟩
  change J/1^2<h+core m t/(core m t/N)+flank m t/R
  rw [one_pow,div_one,div_div_cancel₀ (core_pos m t).ne']
  have g:=div_pos (flank_pos m t) v
  dsimp only [N]
  linarith only [g,neg_le_abs h]

theorem available (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : PhaseRegion.Live m h ℓ t j e) :
    Available m h t j ℓ := by
  cases j
  · exact altitude m t l h
  exact base l ((PhaseOrbitBase.live l w).mp a)

end
end Three.PhaseAnchor
