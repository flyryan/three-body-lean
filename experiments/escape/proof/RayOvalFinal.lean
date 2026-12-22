import RayOvalMoving

/-! The line case has a continuum of genuine velocities over every position in the chamber. -/
namespace Three.RayOval
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry OpenLaw RateRigid RayCycle 
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot} 


variable (c : m.CartesianMotion I p w) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (a : RayCycle.target m b)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 b))
    (f : LineLaunch.AlongLine (p s,w s))
include c i j a l f

theorem chamber (z : m.energy (p s) (w s)=E) :
    m.angular (p s) (w s)=0 ∧
    Trace.hull m (p s,w s)=LineOrbit.chamber m E (p s,w s) ∧
    ∀ q v,(q,v)∈Trace.hull m (p s,w s) → Oval.Full (Trace.hull m (p s,w s)) q := by
  have u:=RayEuler.changes c i j a l
  have d:=LineAll.changes c i f z u
  have k : (p s,w s)∈m.shell E 0:=⟨Trace.valid c _ (Trace.holds i),z,d.1⟩
  have h:=RateVirial.energy_nonneg j a.1 l
    (fun _ t=>(Trace.level k (Trace.contains_arc c i (Trace.holds t))).2.1)
  exact ⟨d.1,d.2.1,fun _ _ t=>full k h f u t⟩

theorem all (e : m.algebraicOnEnergy E S) (y : Trace.arc I p w⊆S) :
    ∀ t∈I, Oval.Full S (p t) := by
  have h := chamber c i j a l f rfl
  have r := RateHull.includes c i e y
  intro t k
  obtain ⟨g,d,x⟩ := h.2.2 _ _ (Trace.contains_arc c i (Trace.holds k))
  exact ⟨g,d,fun _=>r (x _)⟩

end
end Three.RayOval
