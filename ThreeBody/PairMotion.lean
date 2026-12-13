module

public import ThreeBody.PairEquations

/-! # Certification of the scalar hypotheses without estimates on derivatives at the focus -/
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

lemma initial_tilt (R : Response M P T Y Z) : tilt M P Y 0 = 1 := by
  rw [tilt,R.one,mul_one]
  exact div_self (lever_pos M (H.inside _ H.start)).ne'

lemma initial_impulse (R : Response M P T Y Z) : impulse M P Y Z 0 = 0 := by
  simp [impulse,moment,H.rest,R.zero]

lemma tilt_nonneg (R : Response M P T Y Z) (ht : t ∈ Icc 0 T) : 0 ≤ tilt M P Y t := by
  have hy : 0 ≤ Y t := by
    rcases ht.2.eq_or_lt with he|hp
    · rw [he,R.endY]
    exact (R.before _ ⟨ht.1,hp⟩).le
  exact div_nonneg (mul_nonneg (lever_pos M (H.inside _ H.start)).le hy)
    (lever_pos M (H.inside _ ht)).le

lemma impulse_nonneg (R : Response M P T Y Z) (ht : t ∈ Icc 0 T) :
    0 ≤ impulse M P Y Z t := by
  have ha : MonotoneOn (impulse M P Y Z) (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (H.impulse_cont R)
    · rw [interior_Icc]
      exact fun _ he => (H.impulse_deriv R he).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro u hu
    have hi := Ioo_subset_Icc_self hu
    rw [(H.impulse_deriv R hu).deriv]
    exact mul_nonneg (mul_nonneg (torque_pos M (H.inside _ hi) (H.span_pos hi)).le (sq_nonneg _))
      (H.tilt_nonneg R hi)
  exact (H.initial_impulse R).ge.trans (ha H.start ht ht.1)

lemma tilt_le (R : Response M P T Y Z) (ht : t ∈ Icc 0 T) : tilt M P Y t ≤ 1 := by
  have ha : AntitoneOn (tilt M P Y) (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (H.tilt_cont R)
    · rw [interior_Icc]
      exact fun _ he => (H.tilt_deriv R he).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro u hu
    have hi := Ioo_subset_Icc_self hu
    rw [(H.tilt_deriv R hu).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pow_pos H.small _).le)
        (H.impulse_nonneg R hi))
      (add_nonneg (div_nonneg one_pos.le (sq_nonneg _)) (recoil_nonneg _ _ _ _))
  exact (ha H.start ht ht.1).trans (H.initial_tilt R).le

theorem law (R : Response M P T Y Z) (hw : W M (P.x 0) < 0) :
    Power.Law (pair M P T Y Z) := by
  refine ⟨H.small,H.time,?_,?_,H.tilt_cont R,H.impulse_cont R,
    fun _ ht => H.gap_pos ht,fun _ ht => H.inward_nonneg hw ht,
    fun _ ht => ⟨H.tilt_nonneg R ht,H.tilt_le R ht⟩,H.unit,?_,H.initial_tilt R,?_,
    H.initial_impulse R,fun _ ht => H.da (Ioo_subset_Icc_self ht),
    fun _ ht => H.du (Ioo_subset_Icc_self ht),fun _ ht => H.tilt_deriv R ht,
    fun _ ht => H.impulse_deriv R ht⟩
  · exact fun _ ht => (H.da ht).continuousAt.continuousWithinAt
  · exact fun _ ht => (H.du ht).continuousAt.continuousWithinAt
  · simp [pair,inward,H.still,H.rest]
  simp [pair,tilt,R.endY]

end EndFall

end ThreeBody.Release.EndGap
