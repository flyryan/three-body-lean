import RaySingleFinal

/-! A thin launch at a noncentral ordered line has no transverse intercept. -/
namespace Three.RayStrict
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve ExitColumn RealPhase.Data OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal RayTest RayCenter RaySeed RayRows
variable {m : Data} {v q b w Y : Point} {g d s t δ x y a u c : ℝ} {e n ℓ : V ℝ} {r : Snapshot} {H : Track} {h : Params → Track} {E : ℝ} {l : V ℝ}

theorem parallel (th : Thin m r E ℓ n) (sc : Scales m g d 1)
    (p : Sol m g v b H) (k : ready m r n g d v b H)
    (w : Ordered v e x y) (irr : Irregular m x y) : ¬escapes e b := by
  intro z
  have ne := RaySpin.nonzero th sc p k w irr z
  obtain ⟨l,j,u⟩:=z
  obtain ⟨δ,a,h,c⟩:=OpenTest.displaced m w.apart
  have h₀:=RayCenter.reference w irr a.ne'
  have hg:=(ExitDefect.positive sc).ne'
  have s:=RaySeed.samples sc p c k (RayLaunch.detected c h₀ sc hg j u)
  have t:=RayTrial.primary sc w.apart (RayLock.lock th ne w irr) (offset m v δ)
  have o:=RaySingle.primitive w.apart c s t
  exact RayTest.line h₀ hg o (Eventually.of_forall fun _=>rfl)

theorem planar (th : Thin m r E ℓ n) (sc : Scales m g d 1)
    (p : Sol m g v b H) (k : ready m r n g d v b H)
    (w : Ordered v e x y) (irr : Irregular m x y) (j : l ⋆₃ e=0) (u : l≠0) :
    ExitNormal.lies l (run m g v b H 1 d 1 0) := by
  have h:=parallel th sc p k w irr
  rw [ExitNormal.launch p sc u]
  refine ⟨RayAngle.stays w u j,(ExitNormal.sides u).mpr ?_⟩
  have a : ¬active l b:=fun t=>h ⟨l,j,t⟩
  unfold active RayFrame.pos at a
  push Not at a
  rw [dot_comm,dot_comm (edgeAt b .y)]
  exact a

end
end Three.RayStrict
