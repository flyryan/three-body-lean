import RayLaunchVelocity

/-! Every late clock gives instantaneous noncollinearity on sufficiently small displaced launches. -/
namespace Three.RayLaunch
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve ExitColumn RealPhase.Data OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal RayTest RayCenter RayFrame
variable {m : Data} {v q b w Y : Point} {g d s t δ x y a u c : ℝ} {e n ℓ : V ℝ} {r : Snapshot} {H : Track} {h : Params → Track} {F G : ℝ → Point} {B : MixedRead.Test v}

theorem detected (k : TailChart.Branch m v (offset m v δ) h)
    (r : FrameData v (offset m v δ) e x y a u c) (sc : Scales m g d 1) (hg : g≠0)
    (j : n ⋆₃ e=0) (l : RayFrame.pos n b .x ≠ 0 ∨ RayFrame.pos n b .y ≠ 0) :
    ∀ᶠ s in atTop, ∀ᶠ t in towards,
      pole (ExitFamily.Y m g v b (offset m v δ) h t s)≠0 := by
  have f:=FlightAngle.reflection m n
  have hv := RayAngle.stays r.toOrdered (RayAngle.nonzero l) j
  have aux:=TwinForce.symmetric f sc hv (TwinForce.displaced f hv δ) k
  filter_upwards [aux,rate k r.toOrdered.apart (RayAngle.read v n e) g b,
    RayVisibility.visible r m hg j l] with s u q h
  rw [RayAngle.linear r.toOrdered j] at q
  filter_upwards [u,q.eventually (eventually_ne_nhds h)] with t p he
  intro z
  apply he
  rw [RayAngle.zero z,RayAngle.fixed v e p.2,sub_self,zero_div]

end
end Three.RayLaunch
