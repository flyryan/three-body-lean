import TipCriterionFinal

/-! One relative velocity coordinate works at all but finitely many future observation times. -/
namespace Three.TipIntervals
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry OpenLaw RateRigid RayCycle TipCriterion MvPolynomial RateHull RateWidth RateModel RateDates
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot} 


variable (c : m.CartesianMotion I p w) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (a : Entry m b)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 b))
include c i j a l

theorem choice :
    ∃ k : Idx,¬rateEquation (Trace.arc I p w) k ∧
      {t : ℝ | s≤t ∧ ¬every p w I m k t}.Finite := by
  obtain ⟨k,h⟩:=not_forall.mp (TipCriterion.free c i j a l)
  exact ⟨k,h,RateDates.tail c i h j a.1 l⟩

theorem simultaneous :
    ∃ (k : Idx) (A : Set ℝ), A.Finite ∧ ∀ t : ℝ,s≤t → t∉A →
      ∀ (H : ℝ) (T : Set Snapshot),m.algebraicOnEnergy H T → Trace.arc I p w⊆T →
        ∃ u v : ℝ,u<(w t).pair k ∧ (w t).pair k<v ∧
          ∀ x∈Ioo u v,∃ r : Triple,(p t,r)∈T ∧ r.pair k=x := by
  obtain ⟨k,_,f⟩:=choice c i j a l
  refine ⟨k,_,f,fun t g h H T e y=>?_⟩
  have d : every p w I m k t:=Classical.byContradiction fun n=>h ⟨g,n⟩
  exact RateChoice.at_date (d H T e y)

end
end Three.TipIntervals
