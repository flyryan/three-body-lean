import PhaseHeightsArc

/-! The two exact position spaces and the counts are decided without a trajectory. -/
namespace Three.PhaseHeights
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


theorem decide (a : m.Valid r) :
    (∃ I p v,(0:ℝ)∈I ∧ (p 0,v 0)=r ∧ m.CartesianMotion I p v) ∧
    ∀ {I p v s},m.CartesianMotion I p v → s∈I → (p s,v s)=r →
      let S:=arc I p v
      (IsoStart.five S ↔ PhaseStart.test m r) ∧
      (PhaseStart.test m r ↔ profile m (m.angular r.1 r.2) S) ∧
      (PhaseStart.test m r → oneFreeRate S ∧ ¬algebraicRates S) := by
  refine ⟨(PhaseStart.decide a).1,?_⟩
  rintro _ _ _ _ c i rfl
  exact ⟨PhaseStart.exact_arc c i,profile_iff c i,PhaseStart.consequences c i⟩

end
end Three.PhaseHeights
