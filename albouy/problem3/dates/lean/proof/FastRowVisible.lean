import FastRowBasic

/-! An open set where two time slices remain distinguishable. -/
namespace Three.FastRow
noncomputable section
open Filter Topology Set PoleClock
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {O U : Set E} {J : Set ℝ} {M : Submodule ℝ (ℝ → ℝ)}
variable {f g : ℝ × E → ℝ → ℝ} {x : E} {t : ℝ}

/-- Nonvanishing as a germ persists under small changes in the parameter. -/
theorem nearby {h : ℝ × E → ℝ} (r : Ready O h) (k : x ∈ O)
    (p : ¬∀ᶠ s : ℝ in 𝓝 0, h (s,x) = 0) :
    ∀ᶠ y in 𝓝 x, ¬∀ᶠ s : ℝ in 𝓝 0, h (s,y) = 0 := by
  obtain ⟨U,c,W,w,i⟩ := mem_nhds_prod_iff.mp ((r.analytic k).eventually_analyticAt)
  obtain ⟨l,a,b,j⟩ := mem_nhds_iff_exists_Ioo_subset.mp c
  have q : ∃ᶠ s in 𝓝 (0:ℝ), h (s,x) ≠ 0 := by
    intro ne
    exact p (ne.mono fun _ m => by simpa using m)
  obtain ⟨s,y,z⟩ := (q.and_eventually (isOpen_Ioo.mem_nhds b)).exists
  have hv : AnalyticAt ℝ h (s,x) := i ⟨j z,mem_of_mem_nhds w⟩
  have u : ContinuousAt (fun r => h (s,r)) x :=
    (hv.comp (f:=fun r => (s,r)) (x:=x) (analyticAt_const.prod analyticAt_id)).continuousAt
  filter_upwards [w,u.eventually_ne y] with r a' e
  intro d
  have v : AnalyticOnNhd ℝ (fun t => h (t,r)) (Ioo l a) := by
    intro t m
    have h' : AnalyticAt ℝ h (t,r) := i ⟨j m,a'⟩
    exact h'.comp (f:=fun t => (t,r)) (x:=t) (analyticAt_id.prod analyticAt_const)
  exact e (v.eqOn_of_preconnected_of_eventuallyEq (g:=fun _ => 0)
    analyticOnNhd_const isPreconnected_Ioo b d z)

end
end Three.FastRow
