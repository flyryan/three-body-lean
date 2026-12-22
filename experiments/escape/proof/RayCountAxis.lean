import RayEulerFinal

/-! A launch along one axis gives exactly five constraints over positions. -/
namespace Three.RayCount
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry OpenLaw RateRigid RayCycle 
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot} 


variable (c : m.CartesianMotion I p w) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (a : RayCycle.target m b)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 b))
    (k : (p s,w s)∈m.shell E ℓ)
include c i j a l k

theorem five (z : LineLaunch.AlongLine (p s,w s)) :
    (cartEquations (Trace.hull m (p s,w s))).height=
      (positionEquations (Trace.hull m (p s,w s))).height+5 :=
  (PhaseStart.linear (Trace.level k) (Trace.cart_prime k) (Trace.persistent m _)
    (LineLaunch.straight k.1 z)).mpr (RayEuler.ruled_out c i j a l)

theorem criterion : exactOn m (p s,w s) E ℓ ↔ ¬LineLaunch.AlongLine (p s,w s) := by
  refine ⟨fun h t=>?_,RayLabels.complete c i j a l k⟩
  exact CycleHeight.exclusive (Trace.level k) (Trace.cart_prime k) (CycleHeight.four k h)
    (five c i j a l k t)

end
end Three.RayCount
