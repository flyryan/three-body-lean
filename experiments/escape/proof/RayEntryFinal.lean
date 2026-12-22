import RayEntryPlane

/-! A failure of the full plane or spatial slice forces a fixed line already at the original date. -/
namespace Three.RayEntry
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve ExitColumn RealPhase.Data OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal RayTest RayCenter OpenEntry ExitEntry RayRegion RaySeed RealPhase.Data.Restriction RealPhase.Data.Frame
variable {m : Data} {v q b w Y : Point} {g d s t δ x y a u c : ℝ} {e n ℓ : V ℝ} {r : Snapshot} {H : Track} {h : Params → Track} {E : ℝ} {I : Set ℝ} {p l : ℝ → Triple} {z : ℝ → State}

theorem straight (z : m.CartesianMotion I p l) (i : s∈I)
    (j : ∀ᶠ t in atTop, t∈I) (f : Geometry n (p s,l s))
    (w : Ordered v e x y) (irr : Irregular m x y)
    (a : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v))
    (u : Thin m (p s,l s) E ℓ n) :
    LineLaunch.AlongLine (p s,l s) := by
  have h := ExitSpeed.velocity z.project j w.apart a
  obtain ⟨t,ti,v',b,g,d,H,y,r,p₀,o⟩ :=
    (j.and (fits m w irr (z:=fun t=>relative (p t,l t)) a h)).exists
  have k : ready m (p s,l s) n g d v' b H := by
    rw [ready,o]
    exact ⟨(Trace.contains_arc z i (Trace.holds ti)).2,
      (RaySeed.physical n (p t,l t)).mpr (geometry z i ti f)⟩
  obtain ⟨e',w',irr'⟩:=RayBarrier.locks u r p₀ k y
  apply on_axis w'.unit
  intro N l₀ N₀
  have b₀:=RayStrict.planar u r p₀ k w' irr' l₀ N₀
  rw [o] at b₀
  exact Trace.keep_plane (Trace.valid z _ (Trace.holds ti))
    ((ExitNormal.actual N₀).mp b₀) _ (Trace.contains_arc z ti (Trace.holds i))

theorem full (z : m.CartesianMotion I p l) (i : s∈I)
    (j : ∀ᶠ t in atTop, t∈I) (w : Ordered v e x y) (irr : Irregular m x y)
    (a : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v))
    (u : (p s,l s)∈m.shell E ℓ) (f : ¬LineLaunch.AlongLine (p s,l s)) :
    OpenLaw.exactOn m (p s,l s) E ℓ := by
  intro n h
  by_contra r
  exact f (straight z i j h w irr a ⟨u,r⟩)

end
end Three.RayEntry
