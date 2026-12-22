import OpenEntryInverse

/-! A strict invariant hull provides a genuine outgoing launch with two equal terminal speeds. -/
namespace Three.OpenEntry
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data RealPhase.Data.Frame PlaneGap OpenReading OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal ExitNormal ExitFamily ExitEntry
variable {v q b : Point} {m : Data} {n ℓ : V ℝ} {E g d s t : ℝ} {r : Snapshot}
  {H : Track} {I : Set ℝ} {z : ℝ → State} {p u : ℝ → Triple} {x w : Point} {Q Z : ℝ → Point} {h : Params → Track} {δ : ℝ}


theorem represented (c : m.CartesianMotion I p u) (i : s∈I)
    (j : ∀ᶠ t in atTop, t∈I) (f : Geometry n (p s,u s)) (w : Window v)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v))
    (a : Thin m (p s,u s) E ℓ n) :
    ∃ v' b g d H, Window v' ∧ Scales m g d 1 ∧ Sol m g v' b H ∧
      OpenTransfer.seed m (p s,u s) n g d v' b H ∧ balance v' = 0 := by
  have h := ExitSpeed.velocity c.project j w.apart l
  obtain ⟨t,k,v',b,g,d,H,y,r,z,o⟩ :=
    ((admissible c i j f w h).and (fits m w (z:=fun t=>relative (p t,u t)) l h)).exists
  have p₀ : OpenTransfer.seed m (p s,u s) n g d v' b H := by
    rw [OpenTransfer.seed,o]
    exact k
  exact ⟨v',b,g,d,H,y,r,z,p₀,a.launch r z y p₀⟩

end
end Three.OpenEntry
