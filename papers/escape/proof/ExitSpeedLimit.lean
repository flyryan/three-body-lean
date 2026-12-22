import ExitSpeedMeans

/-! Recover the derivative limit with only sublinear acceleration after multiplying by time. -/
namespace Three.ExitSpeed
noncomputable section
open RealPhase
open Filter Topology Set PathForce TailKernel TailChart TailFlight TailPair LaunchChart ExitPlane ExitEntry
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {x : State} {I : Set ℝ} {z : ℝ → State} {Q V A : ℝ→ℝ} {u : ℝ}


lemma secant (q : Tendsto (fun t=>t⁻¹*Q t) atTop (𝓝 u)) :
    Tendsto (fun t=>(Q (2*t)-Q t)/t) atTop (𝓝 u) := by
  have y:=(q.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))).const_mul 2 |>.sub q
  rw [show 2*u-u=u by ring] at y
  apply y.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t h
  simp only [Function.comp_apply,id_eq]
  field_simp

theorem derivative (q : Tendsto (fun t=>t⁻¹*Q t) atTop (𝓝 u))
    (d : ∀ᶠ t in atTop,HasDerivAt Q (V t) t)
    (b : ∀ᶠ t in atTop,HasDerivAt V (A t) t)
    (l : Tendsto (fun t=>t*A t) atTop (𝓝 0)) :
    Tendsto V atTop (𝓝 u) := by
  have t₁ : Tendsto (fun t=>(Q (2*t)-Q t)/t-V t) atTop (𝓝 0):=by
    refine Metric.tendsto_nhds.mpr fun ε e=>?_
    have w : ∀ᶠ t in atTop, |t*A t|<ε:=by
      simpa only [Real.dist_eq,sub_zero] using Metric.tendsto_nhds.mp l ε e
    obtain ⟨R,r⟩:=eventually_atTop.mp (d.and (b.and w))
    filter_upwards [eventually_ge_atTop R,eventually_gt_atTop (0:ℝ)] with t a h
    rw [Real.dist_eq,sub_zero]
    exact diff h (fun x j=>(r x (a.trans j)).1) (fun x j=>(r x (a.trans j)).2.1)
      (fun x j=>(r x (a.trans j)).2.2)
  simpa only [sub_zero,sub_sub_cancel] using (secant q).sub t₁

end
end Three.ExitSpeed
