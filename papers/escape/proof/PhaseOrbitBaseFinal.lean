import PhaseOrbitBaseMidpoint

/-! Same positions, same energy and spin, but strictly nested polynomial families. -/
namespace Three.PhaseOrbitBase
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseMinimum 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}


theorem smaller (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (i : r∈SpinRates.states m h ℓ t true e) (u : LineLaunch.test m r)
    (z : b∈SpinRates.states m h ℓ t true e) (v : PhaseRegion.Active t b) :
    hull m r ⊂ hull m b := by
  rw [PhaseRegion.full l w z v]
  refine ⟨PhaseRegion.includes l w i,fun d=>?_⟩
  obtain ⟨c,_,f⟩:=(LineLaunch.euler i.1.1).mp u
  exact ((PhaseExclusion.criterion z.1 l w z.2.1).mpr v).2.1
    ((LineLaunch.test_iff z.1.1).mpr ⟨c,f b (d z)⟩)

theorem simultaneous (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (g : threshold m t ℓ<h) (e : V ℝ) :
    let S:=SpinRates.states m h ℓ t true e
    ∃ (P U : Triple) (F : ℝ→Triple),
      Axial.H t P.pair=0 ∧ RealPhase.dist P.pair t=size m t ℓ ∧
      Realized m S P U ∧ LineLaunch.test m (P,U) ∧ Function.Injective F ∧
      ∀ x, Realized m S P (F x) ∧ PhaseSector.turns m t (P,F x) ∧
        hull m (P,U) ⊂ hull m (P,F x) ∧ hull m (P,F x)=S := by
  dsimp only
  obtain ⟨P,a,b,F,i,q⟩:=departing l w g e
  have y:=(PhaseBarrier.possible (P:=P) (e:=e) (j:=true) (h:=h) l w).mp ⟨F 0,(q 0).1⟩
  obtain ⟨U,r,_,u⟩:=radial l w y.1 a y.2
  refine ⟨P,U,F,a,b,r,u,i,fun x=>?_⟩
  have z:=(launches l w).mp (q x).1
  have n:PhaseRegion.Active t (P,F x):=.inr (q x).2
  exact ⟨(q x).1,(PhaseExclusion.criterion z.1 l w z.2.1).mpr n,
    smaller l w ((launches l w).mp r) u z n,PhaseRegion.full l w z n⟩

end
end Three.PhaseOrbitBase
