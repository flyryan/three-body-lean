import RayCountAxis

/-! Along a noncentral collinear escape the launch determines whether velocities add one or two independent quantities. -/
namespace Three.RayCount
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry OpenLaw RateRigid RayCycle 
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot} 


variable (c : m.CartesianMotion I p w) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (a : RayCycle.target m b)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 b))
include c i j a l

theorem heights :
    let S := Trace.arc I p w
    ((cartEquations S).height=(positionEquations S).height+4 ∧ ¬LineLaunch.AlongLine (p s,w s)) ∨
    ((cartEquations S).height=(positionEquations S).height+5 ∧ LineLaunch.AlongLine (p s,w s)) := by
  have k : (p s,w s)∈m.shell (m.energy (p s) (w s)) (m.angular (p s) (w s)) :=
    ⟨Trace.valid c _ (Trace.holds i),rfl,rfl⟩
  obtain ⟨u,v⟩:=Trace.same_equations c i
  dsimp only
  rw [u,v]
  by_cases h : LineLaunch.AlongLine (p s,w s)
  · exact Or.inr ⟨five c i j a l k h,h⟩
  exact Or.inl ⟨CycleHeight.four k (RayLabels.complete c i j a l k h),h⟩

theorem free : ¬algebraicRates (Trace.arc I p w) := by
  intro y
  have p₀ := Trace.arc_prime c i
  have u := (rates_iff p₀).mpr y
  have d := Ideal.height_ne_top (Tilt.pos_prime (Trace.at_level c i) p₀).ne_top
  rcases heights c i j a l with ⟨t,_⟩|⟨t,_⟩ <;>
    have e := (ENat.add_le_add_iff_left d).mp (u.ge.trans t.le) <;> norm_num at e

end
end Three.RayCount
