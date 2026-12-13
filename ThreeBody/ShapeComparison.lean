module

public import ThreeBody.ShapeEquality

/-! # Comparing the velocity tensor with a fixed potential-minimizing shape

The reference columns need not themselves be a trajectory. Their common
scale is immaterial. Both inequalities below have useful equality cases.
-/
@[expose] public section
noncomputable section
open Set Real
open scoped RealInnerProductSpace
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι} {u v x y : E}

/-- A regular minimizer of the scale-invariant potential. -/
structure BestShape (D : Euler ι) (u v : E) : Prop where
  pos : 0 < ‖u‖^2 + ‖v‖^2
  reg : D.Regular u v
  least : ∀ x y : E, D.Regular x y →
    D.V u v * √(‖u‖^2+‖v‖^2) ≤ D.V x y * √(‖x‖^2+‖y‖^2)

namespace BestShape
variable (B : BestShape D u v)
include B

/-- At the same size, the tangent inequality bounds the force form
below by the binding potential. Equality requires the minimum. -/
theorem force (hx : D.Regular x y) (hi : 0 < ‖x‖^2+‖y‖^2) :
    (‖u‖^2+‖v‖^2)*D.V x y ≤ (‖x‖^2+‖y‖^2)*(D.force x y).Q u v ∧
    ((‖x‖^2+‖y‖^2)*(D.force x y).Q u v ≤ (‖u‖^2+‖v‖^2)*D.V x y →
      D.V x y * √(‖x‖^2+‖y‖^2) ≤ D.V u v * √(‖u‖^2+‖v‖^2)) := by
  let s := √(‖x‖^2+‖y‖^2) / √(‖u‖^2+‖v‖^2)
  have hj := B.pos
  have hs : 0 < s := div_pos (sqrt_pos.mpr hi) (sqrt_pos.mpr hj)
  have he : s^2 * (‖u‖^2+‖v‖^2) = ‖x‖^2+‖y‖^2 := by
    unfold s
    rw [div_pow,sq_sqrt hi.le,sq_sqrt hj.le,div_mul_cancel₀ _ hj.ne']
  have hz : D.Regular (s • u) (s • v) := by
    intro i
    rw [smul_comm (D.z i) s,← smul_add,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    exact mul_pos hs (B.reg i)
  have hd := D.defect_nonneg hx hz
  have hv : D.V (s • u) (s • v) = D.V u v / s :=
    D.V_scale (LinearIsometryEquiv.refl ℝ E) hs _ _
  rw [Euler.defect,hv,Form.Q_scale] at hd
  have hl : D.V u v / s ≤ D.V x y := by
    rw [div_le_iff₀ hs]
    unfold s
    rw [← mul_div_assoc,le_div_iff₀ (sqrt_pos.mpr hj)]
    exact B.least x y hx
  have hh := mul_nonneg hj.le hd
  rw [← he]
  constructor
  · linarith only [hh,mul_le_mul_of_nonneg_left hl hj.le]
  intro hn
  rw [he]
  have hg : D.V x y ≤ D.V u v / s := by
    apply le_of_mul_le_mul_left _ hj
    linarith only [hh,hn]
  rw [le_div_iff₀ hs] at hg
  unfold s at hg
  rwa [← mul_div_assoc,div_le_iff₀ (sqrt_pos.mpr hj)] at hg

end BestShape

namespace Euler.Path

theorem kinetic_gap (P : Path E) {t : ℝ} (hi : 0 < P.I t) :
    P.radial t ^ 2 ≤ P.I t * P.energy2 t := by
  have h := add_le_add (kinetic_square (P.x t) (P.v t) (P.radial t/P.I t))
    (kinetic_square (P.y t) (P.w t) (P.radial t/P.I t))
  have hh : (P.radial t/P.I t)*P.radial t ≤
      P.energy2 t/2 + (P.radial t/P.I t)^2 * P.I t/2 := by
    unfold energy2 radial I at *
    linarith only [h]
  field_simp at hh
  linarith only [hh]

end Euler.Path

theorem Form.tensor_square (R : Form) (u v : E) {i : ℝ} (hi : 0 < i) (d : ℝ) :
    2*i*d*R.Q u v ≤ i^2*(‖R.X u v‖^2+‖R.Y u v‖^2) + d^2*(‖u‖^2+‖v‖^2) := by
  have h := add_le_add (kinetic_square u (R.X u v) (d/i))
    (kinetic_square v (R.Y u v) (d/i))
  rw [Form.eval_inner]
  field_simp at h
  linarith only [h]

end ThreeBody
