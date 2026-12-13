module

public import ThreeBody.PairRates

/-! # The relative tilt and the scaled impulse in physical time -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.EndGap
open ThreeBody.Uniform Cut
variable {M : Masses} {x y a b c h r p v k T S t u d q n : ℝ} {P : Cut.Track} {Y Z : ℝ → ℝ}

namespace EndFall
variable (H : EndFall M h T P)
include H

lemma tilt_deriv (R : Response M P T Y Z) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (tilt M P Y)
      (-(P.x 0 ^ 3) * impulse M P Y Z t *
        (1 / gap P t ^ 2 + recoil M (P.x t) (normalized P t) (P.x 0))) t := by
  have hi := Ioo_subset_Icc_self ht
  have hr := H.rp _ hi
  have hs := sqrt_pos.mpr hr
  have he := H.small
  have hx := H.inside _ hi
  have hp := hx.1
  have ho := arm_pos M hx
  have hj := J_pos M (P.x t)
  convert! H.tilt_rate R ht using 1
  rw [H.freq _ hi]
  unfold impulse gap recoil normalized lever
  field_simp
  rw [inertia M (P.x t),sq_sqrt hr.le]
  ring

lemma impulse_deriv (R : Response M P T Y Z) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (impulse M P Y Z)
      (torque M (P.x t) (normalized P t) * gap P t ^ 2 * tilt M P Y t) t := by
  have hi := Ioo_subset_Icc_self ht
  have hr := H.rp _ hi
  have he := H.small
  have hx := H.inside _ hi
  have hp := hx.1
  have ho := arm_pos M hx
  convert! H.impulse_rate R ht using 1
  unfold torque normalized gap tilt lever
  field_simp

lemma tilt_cont (R : Response M P T Y Z) : ContinuousOn (tilt M P Y) (Icc 0 T) := by
  have hl : ContinuousOn (fun t => lever M (P.x t)) (Icc 0 T) :=
    fun _ ht => (H.lever_deriv ht).continuousAt.continuousWithinAt
  exact (R.yc.const_mul _).div hl (fun t ht => (lever_pos M (H.inside _ ht)).ne')

lemma impulse_cont (R : Response M P T Y Z) : ContinuousOn (impulse M P Y Z) (Icc 0 T) := by
  have hl : ContinuousOn (fun t => lever M (P.x t)) (Icc 0 T) :=
    fun _ ht => (H.lever_deriv ht).continuousAt.continuousWithinAt
  have hs : ContinuousOn (fun t => slope M (P.x t)) (Icc 0 T) :=
    fun _ ht => (H.slope_deriv ht).continuousAt.continuousWithinAt
  have hj : ContinuousOn (fun t => J M (P.x t)) (Icc 0 T) :=
    fun _ ht => (H.j_deriv ht).continuousAt.continuousWithinAt
  have hm : ContinuousOn (moment M P Y Z) (Icc 0 T) :=
    (hl.mul R.zc).add ((hs.mul H.pc).mul R.yc)
  exact ((H.radius.sqrt.mul hm).div hj (fun t _ => (J_pos M (P.x t)).ne')).mul_const _

end EndFall

end ThreeBody.Release.EndGap
