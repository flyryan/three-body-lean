import CycleTipsFinal

/-! The exceptional window can lie at any of the three labels. -/
namespace Three.CycleLaw
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry OpenLaw RateRigid CycleTips
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot} 


variable (c : m.CartesianMotion I p w) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (a : CycleTips.ordinary b)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 b))
    (k : (p s,w s)∈m.shell E ℓ)
include c i j a l k

set_option maxHeartbeats 800000 in
theorem complete (h : CycleTips.separate I p) : exactOn m (p s,w s) E ℓ := by
  rcases window a with z|z|z
  · exact FlightCases.complete (FlightPair.both m) c i j z l k h.1
  · exact CycleIdeal.transfer c i k
      (FlightCases.complete (FlightPair.both (CycleMass.data m)) (CycleMass.motion c) i j z
        (CycleTips.limit (p:=p) l) (CycleMass.level (r:=(p s,w s)) k) h.move.1)
  have e := CycleMass.motion c
  have k₁ : ((CycleMass.body ∘ p) s,(CycleMass.body ∘ w) s)∈(CycleMass.data m).shell E ℓ :=
    CycleMass.level (r:=(p s,w s)) k
  have k₂ := CycleMass.level (r:=((CycleMass.body ∘ p) s,(CycleMass.body ∘ w) s)) k₁
  have l₁ := CycleTips.limit (p:=p) l
  have l₂ := CycleTips.limit (p:=CycleMass.body ∘ p) l₁
  have u := FlightCases.complete (FlightPair.both (CycleMass.data (CycleMass.data m)))
    (CycleMass.motion e) i j z l₂ k₂ h.move.move.1
  exact CycleIdeal.transfer c i k (CycleIdeal.transfer e i k₁ u)

end
end Three.CycleLaw
