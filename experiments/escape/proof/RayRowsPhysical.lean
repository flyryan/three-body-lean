import RayRowsConstraint

/-! The two transverse equations follow from a thin physical hull whenever the intercept is visible. -/
namespace Three.RayRows
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve ExitColumn RealPhase.Data OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal RayTest RayCenter RaySeed
variable {m : Data} {v q b w Y : Point} {g d s t δ x y a u c : ℝ} {e n ℓ : V ℝ} {r : Snapshot} {H : Track} {h : Params → Track} {E : ℝ} {l : V ℝ}

theorem rows (th : Thin m r E ℓ n) (sc : Scales m g d 1)
    (p : Sol m g v b H) (k : ready m r n g d v b H)
    (w : Ordered v e x y) (irr : Irregular m x y)
    (j : l ⋆₃ e=0) (u : active l b) :
    StraightRows.Rows (RayMass.A m x y) (RayMass.B m x y) x y
      (RayFrame.pos l b .x) (RayFrame.pos l b .y) := by
  obtain ⟨δ,a,h,c⟩ := OpenTest.displaced m w.apart
  have h₀:=RayCenter.reference w irr a.ne'
  have hg:=(ExitDefect.positive sc).ne'
  have s:=RaySeed.samples sc p c k (RayLaunch.detected c h₀ sc hg j u)
  have G:=FlightAngle.reflection m l
  have hv:=RayAngle.stays w (RayAngle.nonzero u) j
  have B:=TwinForce.symmetric G sc hv (TwinForce.displaced G hv δ) c
  have A:=RayTrial.primary sc w.apart (lock th w irr l) (offset m v δ)
  have F : ∀ z, ExitMirror.turn l z=z →
      (RayAngle.read v l e).value z=(RayAngle.read v l e).value v := by
    intro z h
    rw [RayAngle.fixed v e h,RayAngle.zero (RayAngle.collinear w)]
  obtain ⟨f,j₀,f₀⟩:=TwinIntegral.directional c w.apart s B A (RayTrial.auxiliary G sc w.apart F)
  rw [RayAngle.linear w j] at f₀
  exact RayTest.normal h₀ b j hg j₀ f₀

end
end Three.RayRows
