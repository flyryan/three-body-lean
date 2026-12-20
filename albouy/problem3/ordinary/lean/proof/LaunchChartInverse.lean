import LaunchChartAnalytic

/-! An analytic two-sided local inverse near coupling zero. -/
namespace Three.LaunchChart
noncomputable section
open RealPhase PathForce TailKernel TailChart TailFlight TailPair Filter Topology
variable {m : Data} {σ k d ν : ℝ} {x y p : State} {H : Track}


def forward (c : Bundle → State) (z : Bundle) := z.2 + z.1 • c z

theorem forward_zero (c : Bundle → State) (p : State) : forward c (0,p) = p := by
  simp [forward]

theorem forward_at {z : Bundle} {c : Bundle → State} (a : AnalyticAt ℝ c z) :
    AnalyticAt ℝ (forward c) z := analyticAt_snd.add (analyticAt_fst.smul a)

structure Portal (m : Data) (σ : ℝ) (x : State) where
  c : Bundle → State
  W : Bundle → State
  anaC : AnalyticAt ℝ c (0,x)
  anaW : AnalyticAt ℝ W (0,x)
  realization : ∀ᶠ z in 𝓝 ((0,x) : Bundle), Realizes m σ z (c z)
  W0 : W (0,x) = x
  left : ∀ᶠ z in 𝓝 ((0,x) : Bundle), W (z.1,forward c z)=z.2
  right : ∀ᶠ z in 𝓝 ((0,x) : Bundle), forward c (z.1,W z)=z.2

theorem invert (m : Data) (s : σ^2=1) (f : Clear x) : Nonempty (Portal m σ x) := by
  obtain ⟨c,a,u⟩ := realizes_near m s f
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
end Three.LaunchChart
