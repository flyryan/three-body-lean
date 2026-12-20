import FastRowFinal

/-! A quotient with zero derivative near the start of an analytic path returns without a nonvanishing assumption. -/
namespace Three.FastTurn
noncomputable section
open Filter Topology Set PoleClock FastMesh FastRow


variable {F G : ℝ → ℝ} {I : Set ℝ} {P : ℝ}

def Still (F G : ℝ → ℝ) (s : ℝ) :=
  ∃ u v, HasDerivAt F u s ∧ HasDerivAt G v s ∧ u*G s - F s*v = 0

theorem Still.flip {s : ℝ} (h : Still F G s) : Still G F s := by
  obtain ⟨u,v,r,t,k⟩ := h
  exact ⟨v,u,t,r,by linarith⟩

theorem local_ratio (h : ∀ᶠ s in 𝓝 (0:ℝ), Still F G s) (g : G 0 ≠ 0) :
    ∀ᶠ s in 𝓝 (0:ℝ), F s * G 0 = F 0 * G s := by
  obtain ⟨_,_,_,c,_⟩ := h.self_of_nhds
  have ne := c.continuousAt.eventually_ne g
  have d : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt (fun t => F t / G t) 0 s := by
    filter_upwards [ne,h] with t i j
    obtain ⟨u,v,k,m,p⟩ := j
    have w := k.div m i
    rw [p,zero_div] at w
    exact w
  obtain ⟨l,r,u,e⟩ := mem_nhds_iff_exists_Ioo_subset.mp d
  have b (t) (k : t ∈ Ioo l r) : HasDerivAt (fun y => F y / G y) 0 t := e k
  filter_upwards [isOpen_Ioo.mem_nhds u,ne] with t w m
  have s := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (show DifferentiableOn ℝ (fun y => F y / G y) (Ioo l r) from fun y i =>
      (b y i).differentiableAt.differentiableWithinAt)
    (fun y i => (b y i).deriv) w u
  exact (div_eq_div_iff m g).mp s

/-- The cleared identity continues along the segment even if either product vanishes. -/
theorem closed (h : ∀ᶠ s in 𝓝 (0:ℝ), Still F G s) (j : IsPreconnected I)
    (a : AnalyticOnNhd ℝ F I) (b : AnalyticOnNhd ℝ G I) (l : 0 ∈ I) (r : P ∈ I) :
    F P * G 0 = F 0 * G P := by
  have e : ∀ᶠ s in 𝓝 (0:ℝ), F s * G 0 = F 0 * G s := by
    by_cases i : G 0 = 0
    · by_cases p : F 0 = 0
      · exact Eventually.of_forall fun _ => by simp [p,i]
      filter_upwards [local_ratio (h.mono fun _ s => s.flip) p] with s w
      linarith only [w]
    exact local_ratio h i
  exact (a.mul (analyticOnNhd_const (v:=G 0))).eqOn_of_preconnected_of_eventuallyEq
    ((analyticOnNhd_const (v:=F 0)).mul b) j l e r

end
end Three.FastTurn
