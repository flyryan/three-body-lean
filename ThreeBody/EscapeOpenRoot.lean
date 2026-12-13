module

public import ThreeBody.EscapeOpenData

/-! # A local inverse to the planar square-root regularization -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

variable {M : Masses} {E ε a b k d r : ℝ} {p z : Lift.Phase}

namespace Projection
open Lift
variable {P : Start} {x u y v : ℂ}

def half (x : ℂ) := (‖x‖+x.re)/2
def branch (x : ℂ) : ℂ := ⟨√(half x),x.im/(2*√(half x))⟩
def tangent (x u : ℂ) := u * conj (branch x) / 2
def phase (x u y v : ℂ) : Lift.Phase :=
  (branch x,tangent x u,y,v,(‖tangent x u‖^2 - 1)/‖branch x‖^2)

lemma half_cont : Continuous half := by unfold half; fun_prop

lemma branch_cont (hx : 0 < half x) : ContinuousAt branch x := by
  have hh : branch = fun z : ℂ => (↑(√(half z)) : ℂ) +
      (↑(z.im/(2*√(half z))) : ℂ) * Complex.I := by
    funext z
    exact Complex.mk_eq_add_mul_I _ _
  rw [hh]
  have hc : Continuous half := half_cont
  fun_prop (disch := positivity)

lemma half_square (u : ℂ) : half (u^2) = u.re^2 := by
  rw [half,Complex.norm_pow,Complex.sq_norm,Complex.normSq_apply,pow_two,Complex.mul_re]
  ring

lemma branch_square (hu : 0 < u.re) : branch (u^2) = u := by
  rw [branch,half_square,sqrt_sq hu.le]
  apply Complex.ext
  · rfl
  · change (u^2).im / (2*u.re) = u.im
    rw [pow_two,Complex.mul_im]
    field_simp
    ring

lemma square_branch (hx : 0 < half x) : branch x ^ 2 = x := by
  have h := sqrt_pos.mpr hx
  have hh : 4*half x*(half x - x.re) = x.im^2 := by
    unfold half
    have hr := Complex.sq_norm x
    rw [Complex.normSq_apply] at hr
    linear_combination hr
  rw [pow_two]
  apply Complex.ext
  · rw [Complex.mul_re]
    change √(half x)*√(half x) - x.im/(2*√(half x))*(x.im/(2*√(half x))) = x.re
    rw [← sq,sq_sqrt hx.le,← sq,div_pow,mul_pow,sq_sqrt hx.le]
    field_simp
    linarith only [hh]
  · rw [Complex.mul_im]
    change √(half x)*(x.im/(2*√(half x))) + x.im/(2*√(half x))*√(half x) = x.im
    field_simp
    ring

lemma branch_ne (hx : 0 < half x) : branch x ≠ 0 := by
  intro he
  have ht : √(half x) = 0 := congrArg Complex.re he
  exact (sqrt_pos.mpr hx).ne' ht

lemma phase_length (hx : 0 < half x) (u y v : ℂ) : 0 < length (phase x u y v) :=
  sq_pos_of_pos (norm_pos_iff.mpr (branch_ne hx))

lemma phase_base (hx : 0 < half x) (u y v : ℂ) : Lift.base (phase x u y v) = x :=
  square_branch hx

lemma phase_vel (hx : 0 < half x) (u y v : ℂ) : velocity (phase x u y v) = u := by
  change 2 * (u * conj (branch x) / 2) / conj (branch x) = u
  have hn : conj (branch x) ≠ 0 := by simpa using branch_ne hx
  field_simp

lemma phase_defect (hx : 0 < half x) (u y v : ℂ) : defect (phase x u y v) = 1 := by
  change ‖tangent x u‖^2 - (‖tangent x u‖^2 - 1)/‖branch x‖^2 * ‖branch x‖^2 = 1
  rw [div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr (branch_ne hx)))]
  ring

end Projection

end ThreeBody.Release.Escape
