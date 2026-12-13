module

public import ThreeBody.PairForce

/-! # Differential identities for a rotating pair

The area is strictly positive along an unaligned motion. Its square
root normalization removes the common contraction from the two signs.
-/
@[expose] public section
noncomputable section
open Set Real
open scoped RealInnerProductSpace
namespace ThreeBody.Axis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a b v : ℝ → E} {t k A B C D F : ℝ} {w : E}
variable (da : HasDerivAt a (v t) t) (db : HasDerivAt b w t)
variable (hv : v t = A • a t + B • b t)
variable (hw : w = (k*B) • a t + C • b t)
include da db hv hw

lemma area_deriv :
    HasDerivAt (fun s => area2 (a s) (b s)) (2*(A+C)*area2 (a t) (b t)) t := by
  convert! (da.norm_sq.mul db.norm_sq).sub ((da.inner ℝ db).pow 2) using 1
  simp only [area2,hv,hw,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_comm (b t) (a t)]
  ring

lemma root_deriv (h : 0 < area2 (a t) (b t)) :
    HasDerivAt (fun s => √(area2 (a s) (b s))) ((A+C)*√(area2 (a t) (b t))) t := by
  convert! (area_deriv da db hv hw).sqrt h.ne' using 1
  have := sqrt_pos.mpr h
  field_simp
  rw [sq_sqrt h.le]

lemma turn_deriv (dv : HasDerivAt v (D • a t+F • b t) t) :
    HasDerivAt (fun s => turn (a s) (b s) (v s))
      ((A+C)*turn (a t) (b t) (v t)+F*area2 (a t) (b t)) t := by
  convert! (da.norm_sq.mul (dv.inner ℝ db)).sub ((da.inner ℝ db).mul (dv.inner ℝ da))
    using 1
  simp only [turn,area2,hv,hw,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,← real_inner_self_eq_norm_sq,real_inner_comm (b t) (a t)]
  ring

theorem momentum_deriv (h : 0 < area2 (a t) (b t))
    (dv : HasDerivAt v (D • a t+F • b t) t) :
    HasDerivAt (fun s => momentum (a s) (b s) (v s)) (F*√(area2 (a t) (b t))) t := by
  have hp := sqrt_pos.mpr h
  convert! (turn_deriv da db hv hw dv).div (root_deriv da db hv hw h) hp.ne' using 1
  rw [sq_sqrt h.le]
  field_simp
  ring

theorem shear_deriv (h : 0 < area2 (a t) (b t)) :
    HasDerivAt (fun s => shear (a s) (b s))
      ((‖b t‖^2+k*‖a t‖^2)/area2 (a t) (b t) * momentum (a t) (b t) (v t)) t := by
  have hp := sqrt_pos.mpr h
  convert! (da.inner ℝ db).div (root_deriv da db hv hw h) hp.ne' using 1
  unfold momentum
  field_simp
  simp only [turn,area2,hv,hw,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_comm (b t) (a t)]
  ring

end ThreeBody.Axis
