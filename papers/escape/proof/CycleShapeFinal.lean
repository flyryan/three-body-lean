import CycleShapeScale

/-! Any set containing the arc has a triangle and contains a nonequilateral state. -/
namespace Three.CycleShape
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry OpenLaw RateRigid ImpulseSieve CycleTips
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot} 


theorem represented (j : ∀ᶠ t in atTop,t∈I) (a : CycleTips.ordinary b)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 b)) (k : Trace.arc I p w ⊆ S) :
    (∃ r∈S,RealPhase.Data.Restriction.area r≠0) ∧ ¬IsoSample.Equal S := by
  obtain ⟨u,d,t⟩ := (j.and (l.eventually (near a))).exists
  have h : (p u,w u)∈S := k (Trace.holds d)
  constructor
  · refine ⟨_,h,fun e=>t.1 ?_⟩
    rw [scaled (p u,w u) u⁻¹,e,smul_zero]
  intro f
  have g (e i : Edge) : speed (u⁻¹ • (p u).pair) e=speed (u⁻¹ • (p u).pair) i := by
    have a : RealPhase.dist (p u).pair e=RealPhase.dist (p u).pair i := f (p u,w u) h e i
    rw [homogeneous,homogeneous,a]
  exact t.2 ⟨g _ _,g _ _⟩

end
end Three.CycleShape
