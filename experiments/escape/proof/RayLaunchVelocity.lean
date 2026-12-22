import RayLaunchCompare

/-! The comparison at a fixed late clock measures the transverse component of the impulse derivative. -/
namespace Three.RayLaunch
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve ExitColumn RealPhase.Data OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal RayTest RayCenter RayFrame
variable {m : Data} {v q b w Y : Point} {g d s t δ x y a u c : ℝ} {e n ℓ : V ℝ} {r : Snapshot} {H : Track} {h : Params → Track} {F G : ℝ → Point} {B : MixedRead.Test v}

theorem rate (k : TailChart.Branch m v q h) (p : Apart v)
    (B : MixedRead.Test v) (g : ℝ) (b : Point) :
    ∀ᶠ s in atTop, Tendsto (fun t =>
      (B.value (ExitFamily.Y m g v b q h t s) - B.value (ExitFamily.Y m g v 0 q h t s))/t^2)
      towards (𝓝 (B.linear (DU m v g (ExitLine.line s v q) b))) := by
  filter_upwards [OpenRay.first_rate k g b,OpenRay.first_rate k g 0,OpenRay.late p q,
    eventually_gt_atTop (1:ℝ)] with s lb lz r e
  have c (b : Point) := (ExitParameters.rate_an k g b e).continuousAt.tendsto.comp vanishes
  have cb := c b
  have cz := c 0
  simp only [lb,lz,ExitFamily.X_zero,Function.comp_def] at cb cz
  have lim := TwinTrack.rate k p g b (show Tendsto (fun t=>t) towards towards from tendsto_id)
    (tendsto_const_nhds (x:=s)) e r
  simp only [ExitFamily.Y_eq]
  exact compare B cb cz lim

end
end Three.RayLaunch
