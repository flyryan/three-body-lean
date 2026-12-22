import RayCountFinal

/-! A realized zero-spin launch at nonnegative energy cannot have zero relative velocity. -/
namespace Three.RayOval
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry OpenLaw RateRigid RayCycle 
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot} 


lemma moving (k : (q,u)∈m.shell E 0) (h : 0≤E) : u.pair≠0 := by
  intro z
  apply RateDate.spinning k h _ rfl
  refine ⟨0,?_,?_⟩
  · rw [←u.ex,z,cross_zero]
    funext i; rw [at_x]; rfl
  rw [←u.ey,z,cross_zero]
  funext i; rw [at_y]; rfl

theorem full (k : r∈m.shell E 0) (h : 0≤E) (f : LineLaunch.AlongLine r)
    (u : ¬LineLaunch.test m r) (e : (q,v)∈Trace.hull m r) :
    Oval.Full (Trace.hull m r) q := by
  have y:=Trace.level k
  have z:=(LineLaunch.straight k.1 f).fixed y
    (Axial.first_order (fun _ i=>(y i).1) (Trace.persistent m r))
  have g := mt (LineAll.hull_iff k.1 f k.2.1).mpr u
  exact Oval.straight_full y (Trace.cart_prime k) z g (Trace.closed k) e (moving (y e) h)

end
end Three.RayOval
