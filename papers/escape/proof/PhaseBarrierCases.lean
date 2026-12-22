import PhaseBarrierCost

/-! Equality leaves only the transverse rate. Strict feasibility supplies a continuum. -/
namespace Three.PhaseBarrier
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}


theorem boundary (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (k : Layout m t j ℓ e P) (d : toll m t j ℓ=capacity m t j h P) :
    (P,U)∈SpinRates.states m h ℓ t j e ↔ U=rate m t j ℓ (radius t j P) 0 0 := by
  have n:=nonzero l d.le
  have z:room m t j ℓ h P=0:=le_antisymm
    (not_lt.mp (fun q=>d.not_lt ((interior n).mp q))) ((fits n).mpr d.le)
  constructor
  · intro y
    obtain ⟨_,_,c,f,r,g⟩:=(characterize l w).mp y
    obtain ⟨rfl,rfl⟩:=(zero_iff m t j l n c f).mp (g.trans z)
    exact r
  rintro rfl
  exact launch l w k n (((zero_iff m t j l n 0 0).mpr ⟨rfl,rfl⟩).trans z.symm)

theorem continuum (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (k : Layout m t j ℓ e P) (d : toll m t j ℓ<capacity m t j h P) :
    ∃ F : ℝ→Triple, Function.Injective F ∧
      ∀ s : ℝ, (P,F s)∈SpinRates.states m h ℓ t j e ∧ axis t j (F s).pair≠0 := by
  have n:=nonzero l d.le
  have u:=(interior n).mpr d
  choose f p b using solve m t j l n u.le
  refine ⟨fun s=>rate m t j ℓ (radius t j P) (f s) (s*f s),?_,?_⟩
  · intro s v g
    obtain ⟨a,z⟩:=PhaseRates.unique m t j l n g
    rw [←a] at z
    exact mul_right_cancel₀ (b s u).ne' z
  intro s
  refine ⟨launch l w k n (p s),?_⟩
  exact (PhaseRates.along m t j ℓ (radius t j P) (f s) (s*f s)).trans_ne
    (smul_ne_zero (b s u).ne' l)

end
end Three.PhaseBarrier
