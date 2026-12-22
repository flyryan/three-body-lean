import TipCriterionShape

/-! The two possible height differences on a noncentral escape, and their launch tests. -/
namespace Three.TipCriterion
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry OpenLaw RateRigid RayCycle ImpulseSieve
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot} 


variable (c : m.CartesianMotion I p w) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (a : Entry m b)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 b))
include c i j a l

def special (m : Data) (b : Point) (r : Snapshot) : Prop :=
  if pole b=0 then LineLaunch.AlongLine r else ∃ t,IsoCartesian.test m t r

theorem heights :
    let S := Trace.arc I p w
    ((cartEquations S).height=(positionEquations S).height+4 ∧ ¬special m b (p s,w s)) ∨
    ((cartEquations S).height=(positionEquations S).height+5 ∧ special m b (p s,w s)) := by
  rcases a.split with d|d
  · simpa only [special,ite_eq_right d.1,IsoCartesian.arc_iff c i] using CycleHeight.heights c i j d l
  simpa only [special,ite_eq_left d.2.1] using RayCount.heights c i j d l

theorem free : ¬algebraicRates (Trace.arc I p w) := by
  rcases a.split with d|d
  · exact CycleHeight.free c i j d l
  exact RayCount.free c i j d l

theorem criterion (k : (p s,w s)∈m.shell E ℓ) :
    exactOn m (p s,w s) E ℓ ↔ ¬special m b (p s,w s) := by
  rcases a.split with d|d
  · rw [special,ite_eq_right d.1]
    exact CycleHeight.criterion c i j d l k
  rw [special,ite_eq_left d.2.1]
  exact RayCount.criterion c i j d l k

end
end Three.TipCriterion
