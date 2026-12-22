import CycleHeightFull

/-! Five additional constraints relative to positions correspond to the repeated-side launch test. -/
namespace Three.CycleHeight
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry OpenLaw RateRigid CycleTips
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot} 


variable (c : m.CartesianMotion I p w) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (a : CycleTips.ordinary b)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 b))
    (k : (p s,w s)∈m.shell E ℓ)
include c i j a l k

theorem five :
    (cartEquations (Trace.hull m (p s,w s))).height=
      (positionEquations (Trace.hull m (p s,w s))).height+5 ↔
    ∃ t,IsoCartesian.test m t (p s,w s) := by
  obtain ⟨n,h⟩ := CycleShape.represented j a l (Trace.contains_arc c i)
  rw [PhaseCount.repeated_iff (Trace.level k) (Trace.cart_prime k) (Trace.persistent _ _) n,
    and_iff_left h]
  exact exists_congr fun _=>IsoCartesian.hull_iff k.1

theorem criterion : exactOn m (p s,w s) E ℓ ↔ ¬∃ t,IsoCartesian.test m t (p s,w s) := by
  refine ⟨fun f y=>?_,CycleLaw.initial c i j a l k⟩
  exact exclusive (Trace.level k) (Trace.cart_prime k) (four k f) ((five c i j a l k).mpr y)

end
end Three.CycleHeight
