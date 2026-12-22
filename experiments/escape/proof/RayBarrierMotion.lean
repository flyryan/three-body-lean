import RayRegionFinal

/-! A thin physical motion near the ordered diagram must still have collinear velocity limits. -/
namespace Three.RayBarrier
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve ExitColumn RealPhase.Data OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal RayTest RayCenter OpenEntry RayRegion RaySeed
variable {m : Data} {v q b w Y : Point} {g d s t δ x y a u c : ℝ} {e n ℓ : V ℝ} {r : Snapshot} {H : Track} {h : Params → Track} {E : ℝ} {I : Set ℝ} {p l : ℝ → Triple}

theorem collinear (z : m.CartesianMotion I p l) (i : s∈I)
    (j : ∀ᶠ t in atTop, t∈I) (f : Geometry n (p s,l s)) (w : Area m v)
    (y : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v))
    (a : Thin m (p s,l s) E ℓ n) :
    pole v=0 := by
  by_contra h
  have b : Window v := ⟨h,w.unequalX,w.unequalY⟩
  by_cases c : m.m₁=m.m₃
  · have r := ExitSpeed.velocity z.project j b.apart y
    obtain ⟨t,k,d⟩:= (j.and (OpenEntry.admissible z i j f b r)).exists
    exact w.separate c (sub_eq_zero.mp (b.only (a.forbid z k j y d)))
  exact a.2 (OpenLaw.unequal z i j b y a.1 c n f)

end
end Three.RayBarrier
