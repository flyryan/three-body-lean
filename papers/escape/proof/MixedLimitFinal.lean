import MixedLimitMean

/-! The rescaled difference only uses the first relative displacement. -/
namespace Three.MixedLimit
noncomputable section
open RealPhase Filter Topology Set OpenBox
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x y : E} {a b : ℝ → E} {f : ℝ × E → ℝ} {t r : ℝ}


theorem comparison (h : AnalyticAt ℝ f (0,x)) (z : ∀ᶠ p in 𝓝 x, f (0,p)=0)
    (u : Tendsto a towards (𝓝 x)) (v : Tendsto b towards (𝓝 x))
    (g : Tendsto (fun t => t⁻¹ • (a t-b t)) towards (𝓝 y)) :
    Tendsto (fun t => (f (t,a t)-f (t,b t))/t^2) towards
      (𝓝 (fderiv ℝ (time f) (0,x) (0,y))) := by
  obtain ⟨r,d,l⟩ := choose_sample h z u v
  have q : Tendsto (fun t => t⁻¹ • ((r t,a t)-(r t,b t))) towards (𝓝 (0,y)) := by
    have b₀ : Tendsto (fun _ : ℝ => (0:ℝ)) towards (𝓝 0) := tendsto_const_nhds
    apply (b₀.prodMk_nhds g).congr'
    filter_upwards with t
    exact Prod.ext (show (0:ℝ) = t⁻¹ • (r t-r t) by rw [sub_self,smul_zero]) rfl
  have j := ExitDifferential.moving (strict h) (d.prodMk_nhds u) (d.prodMk_nhds v) q
  apply j.congr'
  filter_upwards [l] with t e
  rw [e.2,smul_eq_mul]
  simp only [div_eq_mul_inv]
  ring

theorem anchored (h : AnalyticAt ℝ f (0,x)) (z : ∀ᶠ p in 𝓝 x, f (0,p)=0)
    (u : Tendsto a towards (𝓝 x)) (v : Tendsto b towards (𝓝 x))
    (g : Tendsto (fun t => t⁻¹ • (a t-b t)) towards (𝓝 y))
    (k : ∀ᶠ t in towards, f (t,b t)=0) :
    Tendsto (fun t => f (t,a t)/t^2) towards
      (𝓝 (fderiv ℝ (time f) (0,x) (0,y))) := by
  apply (comparison h z u v g).congr'
  filter_upwards [k] with t e
  rw [e,sub_zero]

end
end Three.MixedLimit
