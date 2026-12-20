import PoleEllipseShape

/-! Analytic dependence on the eccentric anomaly. -/
namespace Three.PoleEllipse
noncomputable section
open Filter Topology
namespace Seed
variable (p : Seed)
open Real


lemma analytic_R (t : ℝ) : AnalyticAt ℝ p.R t :=
  (analyticAt_const.add (analyticAt_const.mul Real.analyticAt_cos)).add
    (analyticAt_const.mul Real.analyticAt_sin)

lemma analytic_X (t : ℝ) : AnalyticAt ℝ p.X t :=
  ((Real.analyticAt_cos.smul analyticAt_const).add
    (Real.analyticAt_sin.smul analyticAt_const)).add analyticAt_const

lemma analytic_U (t : ℝ) : AnalyticAt ℝ p.U t :=
  (Real.analyticAt_sin.neg.smul analyticAt_const).add
    (Real.analyticAt_cos.smul analyticAt_const)

lemma analytic_speed (w t : ℝ) : AnalyticAt ℝ (p.speed w) t :=
  (analyticAt_const.div (p.analytic_R t) (p.positive t).ne').smul (p.analytic_U t)

lemma analytic_date {w : ℝ} (hw : 0 < w) (t : ℝ) : AnalyticAt ℝ (p.date w) t :=
  (((analyticAt_const.mul analyticAt_id).add (analyticAt_const.mul Real.analyticAt_sin)).add
    (analyticAt_const.mul (analyticAt_const.sub Real.analyticAt_cos))).div analyticAt_const hw.ne'

lemma derivative_R (t : ℝ) : HasDerivAt p.R (p.dR t) t := by
  have h := ((hasDerivAt_const t p.a).add ((hasDerivAt_cos t).const_mul p.c)).add
    ((hasDerivAt_sin t).const_mul p.b)
  convert h using 1
  · rfl
  unfold dR
  ring

lemma derivative_date (w t : ℝ) : HasDerivAt (p.date w) (p.R t/w) t := by
  have h := ((((hasDerivAt_id' t).const_mul p.a).add ((hasDerivAt_sin t).const_mul p.c)).add
    (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_cos t)).const_mul p.b)).div_const w
  convert h using 1
  · rfl
  unfold R
  ring

end Seed

end
end Three.PoleEllipse
