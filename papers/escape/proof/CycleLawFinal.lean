import CycleLawApply

/-! One launch with no persistent equal-side test is sufficient. -/
namespace Three.CycleLaw
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry OpenLaw RateRigid CycleTips
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot} 


lemma separated (c : m.CartesianMotion I p w) (i : s∈I)
    (h : ¬∃ t,IsoCartesian.test m t (p s,w s)) : CycleTips.separate I p := by
  have e : ¬IsoCartesian.detected (Trace.arc I p w) := fun g=>h ((IsoCartesian.arc_iff c i).mp g)
  unfold IsoCartesian.detected at e
  push Not at e
  obtain ⟨_,⟨t,k,rfl⟩,u⟩:=e
  refine ⟨⟨t,k,u .z⟩,⟨t,k,u .x⟩,⟨t,k,Ne.symm ?_⟩⟩
  exact u .y

theorem initial (c : m.CartesianMotion I p w) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (a : CycleTips.ordinary b)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 b))
    (k : (p s,w s)∈m.shell E ℓ)
    (h : ¬∃ t,IsoCartesian.test m t (p s,w s)) : exactOn m (p s,w s) E ℓ :=
  complete c i j a l k (separated c i h)

end
end Three.CycleLaw
