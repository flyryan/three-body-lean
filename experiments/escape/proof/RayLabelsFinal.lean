import RayLabelsAxis

/-! Any ordering of three distinct noncentral collinear velocity limits gives the full physical hull off a fixed line. -/
namespace Three.RayLabels
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry OpenLaw RateRigid RayCycle CycleMass
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot} 

theorem ordered (c : m.CartesianMotion I p w) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (a : RayCycle.target m b)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 b))
    (k : (p s,w s)∈m.shell E ℓ) (f : ¬LineLaunch.AlongLine (p s,w s))
    (z : RayCycle.forward b) : exactOn m (p s,w s) E ℓ := by
  obtain ⟨e,u⟩:=RayRegion.ordered z a.2.1
  exact RayEntry.full c i j u ((RayCenter.not_scale u m).mpr a.2.2) l k f

set_option maxHeartbeats 800000 in
theorem complete (c : m.CartesianMotion I p w) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (a : RayCycle.target m b)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 b))
    (k : (p s,w s)∈m.shell E ℓ) (f : ¬LineLaunch.AlongLine (p s,w s)) :
    exactOn m (p s,w s) E ℓ := by
  have k₁ : ((CycleMass.body ∘ p) s,(CycleMass.body ∘ w) s)∈(CycleMass.data m).shell E ℓ :=
    CycleMass.level (r:=(p s,w s)) k
  have f₁ : ¬LineLaunch.AlongLine ((CycleMass.body ∘ p) s,(CycleMass.body ∘ w) s) :=
    fun v=>f (axis k.1 v)
  rcases RayCycle.order a.1 a.2.1 with z|z|z
  · exact ordered c i j a l k f z
  · exact CycleIdeal.transfer c i k
      (ordered (CycleMass.motion c) i j (RayCycle.move a) (CycleTips.limit (p:=p) l) k₁ f₁ z)
  have e := CycleMass.motion c
  have k₂ := CycleMass.level (r:=((CycleMass.body ∘ p) s,(CycleMass.body ∘ w) s)) k₁
  have l₁ := CycleTips.limit (p:=p) l
  have l₂ := CycleTips.limit (p:=CycleMass.body ∘ p) l₁
  have u := ordered (CycleMass.motion e) i j (RayCycle.move (RayCycle.move a)) l₂ k₂
    (fun v=>f₁ (axis k₁.1 v)) z
  exact CycleIdeal.transfer c i k (CycleIdeal.transfer e i k₁ u)

end
end Three.RayLabels
