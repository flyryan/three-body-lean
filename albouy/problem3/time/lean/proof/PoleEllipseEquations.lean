import PoleEllipseAnalytic
import PoleEllipseEndpoints

/-! The ordinary Newton equations in the increasing date parameter. -/
namespace Three.PoleEllipse
noncomputable section
open Filter Topology
namespace Seed
variable (p : Seed)
open Real


lemma derivative_X (t : ℝ) : HasDerivAt p.X (p.U t) t := by
  have h := (((hasDerivAt_cos t).smul_const p.A).add
    ((hasDerivAt_sin t).smul_const p.B)).add (hasDerivAt_const t p.C)
  rw [add_zero] at h
  exact h

lemma derivative_U (t : ℝ) : HasDerivAt p.U (p.D t) t :=
  ((hasDerivAt_sin t).neg.smul_const p.A).add ((hasDerivAt_cos t).smul_const p.B)

lemma physical_X {w : ℝ} (hw : 0 < w) (t : ℝ) :
    HasDerivAt p.X (deriv (p.date w) t • p.speed w t) t := by
  rw [(p.derivative_date w t).deriv,speed,smul_smul,
    div_mul_div_cancel₀ hw.ne', div_self (p.positive t).ne',one_smul]
  exact p.derivative_X t

theorem physical_speed (w : ℝ) (t : ℝ) :
    HasDerivAt (p.speed w)
      (deriv (p.date w) t • ((-(w^2*p.a) / len (p.X t)^3) • p.X t)) t := by
  have hr := (p.positive t).ne'
  have h := (((hasDerivAt_const t w).div (p.derivative_R t) hr).smul (p.derivative_U t))
  rw [(p.derivative_date w t).deriv,p.radius]
  convert h using 1
  · rfl
  funext i
  have e := congrFun (p.radial_law t) i
  simp only [Pi.div_apply,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul] at e ⊢
  field_simp
  linear_combination -w * e

end Seed

end
end Three.PoleEllipse
