module

public import ThreeBody.PairCriterion
public import ThreeBody.SlowTriangle

/-! # The pair condition excludes every speed on one line of velocities -/
@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace ThreeBody.Unequal
open Scalene (Plane xy)

/-- Project the first point onto the directed side from body two to
body three. The pair center has coordinate 41/67 on this scale. -/
theorem projection_position :
    ⟪Axis.x Q,Q.1-Q.2.1⟫ / ‖Axis.x Q‖^2 = 8/13 ∧
    M.m₃/(M.m₂+M.m₃) = 41/67 ∧
    ⟪Axis.x Q,Axis.y M Q⟫ = 3/20 := by
  rw [show ‖Axis.x Q‖^2 = 13/20 from geometry.2.2.1]
  norm_num [M,Q,Axis.x,Axis.y,rightGap,xy,PiLp.inner_apply,
    Real.inner_apply,Fin.sum_univ_succ]

theorem pair_velocity (s : ℝ) :
    Axis.x (slow s) = (-(2933/3000)*s) • Axis.x Q := by
  ext i
  fin_cases i <;> norm_num [Axis.x,rightGap,slow,Q,xy] <;> ring

/-- Regardless of the third velocity, no direct launch can have
a radial relative velocity on this particular pair. -/
theorem necessary_turn {V : Bodies Plane} {b : Plane} {t : ℝ} (H : Collapse M Q b t V) :
    Axis.turn (Axis.x Q) (Axis.y M Q) (Axis.x V) < 0 :=
  H.turn_test (by norm_num [M]) (by rw [projection_position.2.2];norm_num)

theorem no_pair_radial {V : Bodies Plane} {a : ℝ}
    (hv : Axis.x V = a • Axis.x Q) (b : Plane) (t : ℝ) :
    ¬Collapse M Q b t V := by
  intro H
  have hh := necessary_turn H
  rw [hv,Axis.turn,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at hh
  linarith only [hh]

/-- Includes every real multiplier, with no upper bound on energy. -/
theorem all_speeds (s t : ℝ) (b : Plane) : ¬Collapse M Q b t (slow s) :=
  no_pair_radial (pair_velocity s) b t

theorem other_solution (s : ℝ) (he : 0 ≤ M.energyOf Q (slow s)) (b : Plane) :
    ∃! z : ℝ × Bodies Plane, Collapse M Q b z.1 z.2 ∧
      M.energyOf Q z.2 = M.energyOf Q (slow s) ∧ z.2 ≠ slow s := by
  obtain ⟨z,h,hu⟩ := physical_energy M geometry.1 b he
  refine ⟨z,⟨h.1,h.2,fun heq => all_speeds s z.1 b (heq ▸ h.1)⟩,?_⟩
  exact fun w hw => hu w ⟨hw.1,hw.2.1⟩

end ThreeBody.Unequal
