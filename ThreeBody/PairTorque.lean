module

public import ThreeBody.PairFrame

/-! # The transverse force and two exact cancellations in Jacobi coordinates -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.EndGap
open ThreeBody.Uniform Cut
variable {M : Masses} {x y a b c h r p v k T S t u d q n : ℝ} {P : Cut.Track} {Y Z : ℝ → ℝ}

lemma pull_eq (M : Masses) (hx : x ∈ Ioo (0:ℝ) 1) :
    x * g M x - W M x = pull M x / x^2 := by
  have := hx.1
  have := sub_pos.mpr hx.2
  unfold g W pull pairGM thirdGM
  field_simp
  ring

lemma cancel_velocity (M : Masses) (x : ℝ) :
    Cut.C M * lever M x - share M * J M x - Cut.A M x * slope M x = 0 := by
  have := add_pos M.h₁ M.h₂
  unfold Cut.C lever arm slope J Cut.A share
  field_simp
  ring

set_option maxHeartbeats 2000000 in
lemma cancel_force (M : Masses) (hx : x ∈ Ioo (0:ℝ) 1) :
    lever M x * Cut.B M x + slope M x * W M x =
      thirdGM M * J M x / weight M * (x * (x^2 - 3*x + 3)/(1-x)^3) := by
  have := hx.1
  have := sub_pos.mpr hx.2
  have := add_pos M.h₁ M.h₂
  have := M.h₃
  unfold Cut.B load g W lever arm slope J share thirdGM weight
  field_simp
  ring

lemma moment_eq (M : Masses) (hx : x ∈ Ioo (0:ℝ) 1) (p v y z : ℝ) :
    slope M x * p * z + lever M x * (drift M x p v * z + restoring M x p * y) +
    (-2 * share M * p * p + slope M x * (W M x + v*p/2)) * y +
    slope M x * p * (-z) =
    drift M x p v * (lever M x * z + slope M x * p * y) +
    (thirdGM M * J M x / weight M * (x * (x^2 - 3*x + 3)/(1-x)^3)) * y := by
  rw [← cancel_force M hx]
  have hv := cancel_velocity M x
  have hj := J_pos M x
  unfold drift restoring
  field_simp
  linear_combination 4 * y * p ^ 2 * hv

end ThreeBody.Release.EndGap
