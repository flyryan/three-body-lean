import OpenBarrierWindow

/-! A scalene escape fills the required part of the level from any chosen launch. -/
namespace Three.OpenBarrier
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data RealPhase.Data.Frame PlaneGap OpenReading
variable {v q b : Point} {m : Data} {n ℓ : V ℝ} {E g d s t : ℝ} {r : Snapshot}
  {H : Track} {I : Set ℝ} {z : ℝ → State} {p u : ℝ → Triple}


def Thin (m : Data) (r : Snapshot) (E : ℝ) (ℓ n : V ℝ) :=
  r ∈ m.shell E ℓ ∧ ¬slice m E ℓ n ⊆ Trace.hull m r

theorem Thin.forbid (h : Thin m r E ℓ n)
    (c : m.CartesianMotion I p u) (i : s∈I) (j : ∀ᶠ t in atTop, t∈I)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v))
    (k : SampleMode.chosen (Trace.ideal m r) n (p s).pair (u s).pair) :
    ¬Scalene v := by
  intro a
  have p₀ : (p s,u s) ∈ Trace.hull m r := ⟨Trace.valid c _ (Trace.holds i),k.1.2⟩
  have y := Trace.level h.1 p₀
  have t := Trace.smallest (Trace.level h.1) (Trace.closed h.1) (Trace.persistent m r) p₀
  apply h.2
  by_cases e : n = 0
  · subst n
    have d : ExitSpatial.outside (p s,u s) := SampleMode.actual_spatial k.2
    rw [ExitSpatial.hull c i j a l y d] at t
    exact fun _ g => t g.1
  · have d : inPlane n (p s,u s) :=
      (ExitNormal.actual e).mp ((SampleMode.planar e).mp k.2)
    rwa [ExitFlat.complete c i j a l ⟨y,d⟩ e] at t

theorem Thin.force (h : Thin m r E ℓ n) (c : m.Motion I z) (i : s∈I)
    (j : ∀ᶠ t in atTop, t∈I) (l : ExitSpeed.flight v z) (w : Window v)
    (k : SampleMode.chosen (Trace.ideal m r) n (z s).1 (z s).2) :
    balance v = 0 := by
  apply w.only
  apply h.forbid c.lift i j
  · simpa only [body_pair] using (show Tendsto (fun t => t⁻¹ • (z t).1) atTop (𝓝 v) from l)
  · simpa only [body_pair] using k

end
end Three.OpenBarrier
