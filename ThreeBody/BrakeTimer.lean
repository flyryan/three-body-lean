module

public import ThreeBody.BrakeAngle

/-! # Uniform time bound by testing the tensor on a triangle of the same energy -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Brake
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S t r : ℝ} {P Q : Path E}

lemma norm_control (R : Form) (x y : E) {i : ℝ} (hi : 0 < i)
    (hs : ‖x‖^2+‖y‖^2 = i) :
    (R.Q x y)^2 ≤ i*(‖R.X x y‖^2+‖R.Y x y‖^2) := by
  have hh := R.tensor_square x y hi (R.Q x y)
  rw [hs] at hh
  apply le_of_mul_le_mul_left _ hi
  linarith only [hh]

namespace Arc
variable [Nonempty ι] (H : Arc D T P)
include H

lemma trial_strict {x y : E} (hx : D.Regular x y) {h : ℝ} (he : P.h D 0 = -h)
    (ha : D.V x y = h) (ht : t ∈ Ioo 0 T) :
    h < (D.force (P.x t) (P.y t)).Q x y := by
  have hb := D.defect_nonneg (H.regular (Ioo_subset_Ico_self ht)) hx
  unfold Euler.defect at hb
  linarith only [hb,ha,H.moving ht,H.speed (Ioo_subset_Ico_self ht),he]

theorem trial_time (hp : Rest P) {x y : E} (hx : D.Regular x y)
    {i h d : ℝ} (he : P.h D 0 = -h) (ha : D.V x y = h) (hi : 0 < i)
    (hs : ‖x‖^2+‖y‖^2 = i) (hd : 0 < d) (hz : d^2 = i*h) :
    d/i*T < π/2 := by
  refine angle_time (f := fun s => -(P.tensor s).Q x y) H.time hi hd hz
    (by rw [hp.zero,neg_zero]) (H.fixed_cont x y).neg ?_
  intro u hu
  have hw := ((H.fan.jet hu).fixed x y).neg
  rw [Euler.matrix_zero] at hw
  refine ⟨_,hw,?_⟩
  rw [neg_sq]
  linarith only [norm_control (P.tensor u) x y hi hs,
    mul_lt_mul_of_pos_left (H.trial_strict hx he ha hu) hi]

end Arc

end ThreeBody.Brake
