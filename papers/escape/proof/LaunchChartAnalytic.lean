import LaunchChartFields

/-! Both the regular correction and its value at zero coupling vary analytically. -/
namespace Three.LaunchChart
noncomputable section
open RealPhase PathForce TailKernel TailChart TailFlight TailPair Filter Topology
variable {m : Data} {σ k d ν : ℝ} {x y p : State} {H : Track}


theorem correction_at {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {x : Y} {f : Y → State} {h : Y → Track} (m : Data) (σ : ℝ)
    (u : AnalyticAt ℝ f x) (v : AnalyticAt ℝ h x)
    (n : Apart (top σ (f x))) (w : Safe (state (top σ (f x)) (h x))) :
    AnalyticAt ℝ (fun z => correction m σ (f z) (h z)) x := by
  have b := top_at u σ
  have r := R_an m b v n w
  have a := (PathForce.analytic m n).comp_of_eq b rfl
  have P₀ := P_at r half
  have M₀ := M_at r half
  have c (t : ℝ) : AnalyticAt ℝ (fun _ : Y => t) x := analyticAt_const
  have pair := (((c (2*Real.log (1/2))).smul a).add
    ((c 2).smul (P₀.sub ((c 4).smul M₀)))).prod
    ((c (-σ)).smul (((c ((1/2)^2)).smul a).add ((c 2).smul M₀)))
  exact pair

theorem realizes_near (m : Data) (s : σ^2=1) (f : Clear x) :
    ∃ c : Bundle → State, AnalyticAt ℝ c (0,x) ∧
      ∀ᶠ z in 𝓝 ((0,x) : Bundle), Realizes m σ z (c z) := by
  have g := f.free s
  obtain ⟨h,u⟩ := TailChart.solve m g
  let H : Bundle → Track := h ∘ source σ
  have t := source_at σ (0,x)
  have a : AnalyticAt ℝ H (0,x) := u.analytic.comp_of_eq t rfl
  have e : H (0,x)=drive m 0 (top σ x) (base σ x) := u.initial
  have v : Safe (state (top σ x) (H (0,x))) := by rw [e]; exact g.safe m
  refine ⟨fun z => correction m σ z.2 (H z),correction_at m σ analyticAt_snd a g.away v,?_⟩
  have w : Tendsto (source σ) (𝓝 ((0,x) : Bundle)) (𝓝 (0,top σ x,base σ x)) :=
    t.continuousAt
  filter_upwards [w.eventually u.solutions] with z hz
  exact ⟨H z,hz,rfl⟩

theorem first_at (m : Data) (s : σ^2=1) (f : Clear x) :
    AnalyticAt ℝ (first m σ) x := by
  obtain ⟨c,a,h⟩ := realizes_near m s f
  let w : State → Bundle := fun p => (0,p)
  have b : AnalyticAt ℝ w x := analyticAt_const.prod analyticAt_id
  have l := a.comp_of_eq b (show w x = (0,x) from rfl)
  apply l.congr
  have v : Tendsto w (𝓝 x) (𝓝 (0,x)) := b.continuousAt
  filter_upwards [v.eventually h] with p hp
  exact Realizes.zero hp

end
end Three.LaunchChart
