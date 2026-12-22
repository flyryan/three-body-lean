import ExitEntryOpen

/-! The position and velocity at a finite date in the one-sided chart. -/
namespace Three.ExitEntry
noncomputable section
open RealPhase
open Filter Topology Set PathForce TailKernel TailChart TailFlight TailPair LaunchChart ExitPlane 
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {x : State} {I : Set ℝ} {z : ℝ → State}


lemma forward_side (m : Data) (a : TailChart.Free (top 1 x) (base 1 x)) :
    ∃ c : Bundle → State, AnalyticAt ℝ c (0,x) ∧
      ∀ᶠ z in 𝓝 ((0,x) : Bundle), Realizes m 1 z (c z) := by
  obtain ⟨h,p⟩:=TailChart.solve m a
  let F : Bundle → Track := h ∘ source 1
  have s:=source_at 1 (0,x)
  have d : AnalyticAt ℝ F (0,x):=p.analytic.comp_of_eq s rfl
  have j : F (0,x)=drive m 0 (top 1 x) (base 1 x):=p.initial
  have w : Safe (state (top 1 x) (F (0,x))):=by rw [j];exact a.safe m
  refine ⟨fun z=>LaunchChart.correction m 1 z.2 (F z),
    correction_at m 1 analyticAt_snd d a.away w,?_⟩
  have e : Tendsto (source 1) (𝓝 ((0,x) : Bundle)) (𝓝 (0,top 1 x,base 1 x)):=s.continuousAt
  filter_upwards [e.eventually p.solutions] with z g
  exact ⟨F z,g,rfl⟩

end
end Three.ExitEntry
