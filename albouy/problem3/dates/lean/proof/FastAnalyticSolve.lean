import FastAnalyticPath

/-! The Newtonian path solves the same integral equation on both sides of the chosen date. -/
namespace Three.FastAnalytic
noncomputable section
open Filter Topology Set RealPhase TailKernel MvPolynomial
variable {σ : Type} [Fintype σ] {I : Set ℝ} {t s : ℝ}
variable {x : ℝ → σ → ℝ} {v : σ → MvPolynomial σ ℝ}


omit [Fintype σ] in
lemma integral (j : Runs v I x) (a : Fits I t s) :
    family x t s = base x t + s • operator v (s,family x t s) := by
  ext i r
  let g := form (v i) (family x t s)
  have d (u : ℝ) (z : u ∈ uIcc (0:ℝ) (r:ℝ)) :
      HasDerivAt (fun y : ℝ => x (t+s*y) i) (s * g (clip u)) u := by
    rw [uIcc_of_le r.property.1] at z
    have e : u ∈ unitInterval := ⟨z.1,z.2.trans r.property.2⟩
    have b : HasDerivAt (fun y : ℝ => t+s*y) s u := by
      simpa only [mul_one] using ((hasDerivAt_id' u).const_mul s).const_add t
    have b' : HasDerivAt (fun y => x y i) (eval (x (t+s*u)) (v i)) (t+s*u) :=
      j _ (a ⟨u,e⟩) i
    simp only [g,form_value,clip_eq e,family_eq j a]
    rw [mul_comm]
    exact b'.comp u b
  have q : Continuous (fun u : ℝ => s * g (clip u)) :=
    continuous_const.mul (g.continuous.comp continuous_clip)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt d (q.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul,mul_zero,add_zero] at e
  change family x t s i r = x t i + s * areaMap g r
  rw [family_eq j a,area_eq,area,e]
  ring

theorem solution (j : Runs v I x) (o : IsOpen I) (a : t ∈ I) :
    ∃ Y : ℝ → σ → Seg, AnalyticAt ℝ Y 0 ∧ ∀ᶠ s in 𝓝 (0:ℝ), family x t s = Y s := by
  obtain ⟨Y,u,b⟩ := FastAnalytic.implicit v (base x t)
  have l := tendsto_id.prodMk_nhds (shrinks j o a)
  refine ⟨Y,u,?_⟩
  filter_upwards [small (o.mem_nhds a),l.eventually b] with s k g
  exact g (integral j k)

end
end Three.FastAnalytic
