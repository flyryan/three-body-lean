import RaySeedLaunch

/-! Preservation of the entire collection of physical plane constraints at small positive scales. -/
namespace Three.RaySeed
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve ExitColumn RealPhase.Data OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal RayTest RayCenter ExitNormal OpenEntry
variable {m : Data} {v q b w Y : Point} {g d s t δ x y a u c : ℝ} {e n ℓ : V ℝ} {r : Snapshot} {H : Track} {h : Params → Track} {z z' : State} {E : ℝ}

theorem samples (sc : Scales m g d 1) (p : Sol m g v b H)
    (c : TailChart.Branch m v (offset m v δ) h) (k : ready m r n g d v b H)
    (a : ∀ᶠ s in atTop, ∀ᶠ t in towards,
      pole (ExitFamily.Y m g v b (offset m v δ) h t s)≠0) :
    OpenEquation.samples (Trace.ideal m r) n m g d v b (offset m v δ) h := by
  have j := OpenTransfer.simultaneous (Trace.ideal m r)
    (ExitClock.scaled m g v b (offset m v δ) h d)
    (fun _ ep => ExitClock.yield_law p c (ExitDefect.positive sc).ne' sc.distance
      (OpenTransfer.tail sc p k.1 ep))
  have f := (ExitFlight.solution_near c g b).filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  filter_upwards [j,eventually_gt_atTop (1:ℝ),a] with s y e l
  filter_upwards [y,l,f,self_mem_nhdsWithin] with t i q o b₀
  exact ⟨⟨OpenPlanes.safe sc b₀ o e,i⟩,transfer k.2 q (fun _ j=>OpenPlanes.same sc p b₀ o e j)⟩

end
end Three.RaySeed
