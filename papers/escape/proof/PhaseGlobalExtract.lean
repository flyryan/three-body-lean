import PhaseListFinal

/-! Every proper preserved family gives a finite list, with forced membership at the edge. -/
namespace Three.PhaseGlobal
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow PhaseSpread PhaseRim PhaseList
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ} {T : Set Snapshot} {F : Set ℝ}


theorem extract (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (v : S ⊆ whole m ℓ t true) (a : LineComplete.polynomial m S) (u : m.Persists S)
    (o : S≠whole m ℓ t true) (e : V ℝ) :
    DataSet m t ℓ (seen m ℓ t true e S) (PhaseMidpoint.portion t S) := by
  have y:∀ r∈S,m.Valid r:=fun _ g=>(v g).1
  obtain ⟨z,c⟩:=PhaseMidpoint.necessary l w v a u
  refine ⟨?_,?_,fun _ i=>v i.1,fun _ i=>i.2,z,c,?_⟩
  · by_contra f
    exact o (v.antisymm (PhaseSample.forces l w a u y f))
  · intro h i
    have b:=(PhaseSample.fills l w a.sliced u i).1
    refine ⟨(PhaseOrbitBase.live l w).mp b,?_⟩
    rcases PhaseCut.trichotomy (core m t) (flank m t) (toll m t true ℓ) h with q|q
    · exact False.elim (o (v.antisymm (PhaseSpread.rotating l w a u y i q)))
    exact q
  intro h i g b x
  exact ⟨PhaseCompass.forced l w g a u y i x,PhaseAnnex.inactive x⟩

theorem recover (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (v : S ⊆ whole m ℓ t true) (a : LineComplete.sliced m S) (u : m.Persists S)
    (e : V ℝ) :
    S=pieces m t ℓ e (seen m ℓ t true e S) (PhaseMidpoint.portion t S) := by
  ext r
  constructor
  · intro i
    by_cases n:Active t r
    · have b:=v i
      have f:=PhaseSpread.rebearing (PhasePrice.member l w b.1 b.2 rfl) e
      exact Or.inr ⟨m.energy r.1 r.2,⟨r,i,f,n⟩,f⟩
    exact Or.inl ⟨i,n⟩
  rintro (y|⟨h,b,i⟩)
  · exact y.1
  exact (PhaseSample.fills l w a u b).2 i

end
end Three.PhaseGlobal
