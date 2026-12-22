import OpenOutcomeFinal

/-! The partial derivative is strictly differentiable on the moving pair. -/
namespace Three.MixedLimit
noncomputable section
open RealPhase Filter Topology Set OpenBox
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x y : E} {a b : ℝ → E} {f : ℝ × E → ℝ} {t r : ℝ}


def time (f : ℝ × E → ℝ) (p : ℝ × E) := fderiv ℝ f p (1,0)

lemma strict (h : AnalyticAt ℝ f (0,x)) :
    HasStrictFDerivAt (time f) (fderiv ℝ (time f) (0,x)) (0,x) := by
  have k : AnalyticAt ℝ (fun _ : ℝ × E => ((1,0) : ℝ × E)) (0,x) := analyticAt_const
  have u := h.fderiv.hasStrictFDerivAt.clm_apply k.hasStrictFDerivAt
  exact u.congr_fderiv u.hasFDerivAt.fderiv.symm

lemma partial_time (h : AnalyticAt ℝ f (r,x)) :
    HasDerivAt (fun z : ℝ => f (z,x)) (time f (r,x)) r :=
  h.differentiableAt.hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id' r).prodMk (hasDerivAt_const r x))

lemma strip (h : AnalyticAt ℝ f (0,x)) (l : Tendsto a towards (𝓝 x)) :
    ∀ᶠ t in towards, ∀ r ∈ Icc (0:ℝ) t, AnalyticAt ℝ f (r,a t) := by
  have u := h.eventually_analyticAt
  rw [nhds_prod_eq] at u
  obtain ⟨P,k,Q,j,g⟩ := eventually_prod_iff.mp u
  obtain ⟨ε,e,w⟩ := Metric.eventually_nhds_iff.mp k
  filter_upwards [vanishes.eventually (gt_mem_nhds e),l.eventually j] with t p q
  intro r hr
  apply g _ q
  apply w
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hr.1]
  exact lt_of_le_of_lt hr.2 p

end
end Three.MixedLimit
