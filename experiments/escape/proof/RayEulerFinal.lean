import RayEulerLimit

/-! A central rigid shape is incompatible with the noncentral velocity assumption, even at one date. -/
namespace Three.RayEuler
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry OpenLaw RateRigid RayCycle LineShape
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot} 

theorem ruled_out (c : m.CartesianMotion I p w) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (a : RayCycle.target m b)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 b)) :
    ¬Euler m (Trace.hull m (p s,w s)) := by
  rintro ⟨t,k,h⟩
  apply a.2.2
  exact scale k (limit j l fun _ u=>(h _ (Trace.contains_arc c i (Trace.holds u))).pos)

theorem changes (c : m.CartesianMotion I p w) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (a : RayCycle.target m b)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 b)) :
    ¬LineLaunch.test m (p s,w s) := by
  rw [LineLaunch.euler (Trace.valid c _ (Trace.holds i))]
  exact ruled_out c i j a l

end
end Three.RayEuler
