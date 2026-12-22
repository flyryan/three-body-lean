import PhaseSealActual

/-! Nonempty global polynomial levels exist for all allowed masses and every nonzero angular momentum. -/
namespace Three.PhaseSeal
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow PhaseSpread 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ}


open PhaseMinimum

lemma near_bottom {c d J : ℝ} (a : 0<c) (b : 0<d) (i : 0<J) :
    ∃ k, floorEnergy (c+d) J<k ∧ sealed c d J k := by
  have z:0<4*J:=by positivity
  have r:floorEnergy (c+d) J<min (floorEnergy c J) (floorEnergy (d-c) J):=by
    simp only [floorEnergy,lt_min_iff,neg_lt_neg_iff,div_lt_div_iff_of_pos_right z]
    constructor
    · nlinarith [mul_pos a b]
    nlinarith [mul_pos a b]
  obtain ⟨k,h,p⟩:=exists_between r
  exact ⟨k,h,(lt_min_iff.mp p).1.le,.inr (lt_min_iff.mp p).2⟩

theorem available (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (e : V ℝ) :
    ∃ h, Live m h ℓ t true e ∧ LineComplete.polynomial m (SpinRates.states m h ℓ t true e)
      ∧ m.Persists (SpinRates.states m h ℓ t true e)
      ∧ (cartEquations (SpinRates.states m h ℓ t true e)).IsPrime
      ∧ SpinRates.states m h ℓ t true e ⊂ whole m ℓ t true := by
  obtain ⟨h,q,p⟩:=near_bottom (core_pos m t) (flank_pos m t) (toll_pos m t true l)
  have d:Live m h ℓ t true e:=(PhaseOrbitBase.live l w).mpr q
  refine ⟨h,d,(exact_level l w d).mpr p,stays l w _ _ _,
    (geometry l w d).2.2.2.1,PhaseWhole.subset l w,?_⟩
  intro v
  have a:Live m (h+1) ℓ t true e:=(PhaseOrbitBase.live l w).mpr
    (q.trans (lt_add_one h))
  obtain ⟨r,i,_⟩:=a
  exact (lt_add_one h).ne ((v (PhaseWhole.subset l w i)).1.2.1.symm.trans i.1.2.1)

end
end Three.PhaseSeal
