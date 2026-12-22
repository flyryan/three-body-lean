import OpenBoxFinal

/-! The forward collision-free half-line suffices for inverting this chart. -/
namespace Three.OpenPortal
noncomputable section
open RealPhase Filter Topology SampleMode SampleWindow OpenImpulse OpenBox TailKernel TailChart TailFlight TailPair LaunchChart
variable {v q x z : Point} {m : Data} {n : V ℝ} {s t g d : ℝ} {J : Ideal Phase}
  {Q Z : ℝ → Point} {p : State} {u : Bundle}


theorem right_inverse (m : Data) {x : State}
    (f : TailChart.Free (top 1 x) (base 1 x)) : Nonempty (Portal m 1 x) := by
  obtain ⟨c,a,u⟩ := ExitEntry.forward_side m f
  let o : Bundle := (0,x)
  let H : Bundle × State → State := fun z => -c (z.1.1,z.2)
  have d : AnalyticAt ℝ (fun z : Bundle × State => (z.1.1,z.2)) (o,x) :=
    (analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd
  have e : AnalyticAt ℝ H (o,x) := (a.comp_of_eq d rfl).neg
  obtain ⟨w,b,j,v,h⟩ := ImplicitAnalytic.small (x:=o) analyticAt_snd analyticAt_fst rfl e
  refine ⟨⟨c,w,a,b,u,j,?_,?_⟩⟩
  · let g : Bundle → Bundle × State := fun z => ((z.1,forward c z),z.2)
    have l : AnalyticAt ℝ g o := (analyticAt_fst.prod (forward_at a)).prod analyticAt_snd
    have go : g o = (o,x) := by simp [g,o,forward]
    have t : Tendsto g (𝓝 o) (𝓝 (o,x)) := go ▸ l.continuousAt
    filter_upwards [t.eventually h] with z hz
    symm
    apply hz
    change z.2 = z.2 + z.1 • c z + z.1 • (-c z)
    simp
  · filter_upwards [v] with z hz
    change w z = z.2 + z.1 • (-c (z.1,w z)) at hz
    change w z + z.1 • c (z.1,w z) = z.2
    rw [smul_neg] at hz
    exact eq_sub_iff_add_eq.mp (by simpa [sub_eq_add_neg] using hz)

end
end Three.OpenPortal
