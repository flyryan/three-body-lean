import PhaseRegionActive

/-! Even an Euler midpoint seed stays in the prescribed family. -/
namespace Three.PhaseRegion
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {e : V ℝ}


lemma inactive (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : r∈SpinRates.states m h ℓ t j e) (n : ¬Active t r) :
    j=true ∧ LineLaunch.test m r := by
  unfold Active at n
  push Not at n
  refine ⟨?_,PhaseExclusion.midpoint a.1.1 w n.1 n.2⟩
  cases j
  · exfalso
    apply l
    refine PhaseSector.both a.1 w (PhaseExclusion.fixed l a.2.1) ?_
    change Axial.H t r.1.pair ×₃ Axial.H t r.2.pair=0
    rw [n.1,zero_cross]
  rfl

theorem includes (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : r∈SpinRates.states m h ℓ t j e) :
    hull m r ⊆ SpinRates.states m h ℓ t j e := by
  by_cases n : Active t r
  · exact (full l w a n).le
  obtain ⟨rfl,b⟩:=inactive l w a n
  obtain ⟨k,_,d⟩:=(LineLaunch.euler a.1.1).mp b
  intro z i
  have o:=IsoJets.stays a.1.1 w (PhaseExclusion.orthogonal l a.2.1) i
  have f:=PhaseExclusion.centered i.1 o ((LineLaunch.test_iff i.1).mpr ⟨k,d z i⟩)
  have g:=level a.1 i
  refine ⟨g,SpinAxis.sector g w ⟨o.1,o.2.1,o.2.2.1,o.2.2.2⟩ ?_,by simp⟩
  change Axial.H t z.1.pair ×₃ Axial.H t z.2.pair=0
  rw [f.1,zero_cross]

theorem stays (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (h : ℝ) (j : Bool) (e : V ℝ) : m.Persists (SpinRates.states m h ℓ t j e) := by
  intro I p v c x y i k a
  exact includes l w a (contains_arc c i (holds k))

end
end Three.PhaseRegion
