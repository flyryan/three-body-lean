module

public import ThreeBody.PairRadius

/-! # Differentiating the moment of the transverse variation -/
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

lemma j_deriv (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun t => J M (P.x t)) (2 * Cut.A M (P.x t) * (P.rate t * P.p t)) t := by
  have hl := H.dx _ ht
  have hr := hl.const_sub 1
  convert! ((((hl.pow 2).const_mul (M.m₁*M.m₂)).const_add (M.m₁*M.m₃)).add
    ((hr.pow 2).const_mul (M.m₂*M.m₃))) using 1
  unfold Cut.A
  ring

lemma lever_deriv (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun t => lever M (P.x t)) (slope M (P.x t) * P.rate t * P.p t) t := by
  have hl := H.dx _ ht
  convert! hl.mul ((hl.const_mul (share M)).const_sub 1) using 1
  unfold slope
  ring

lemma slope_deriv (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun t => slope M (P.x t)) (-2 * share M * P.rate t * P.p t) t := by
  convert! ((H.dx _ ht).const_mul (2 * share M)).const_sub 1 using 1
  ring

lemma moment_deriv (R : Response M P T Y Z) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (moment M P Y Z) (P.rate t *
      (drift M (P.x t) (P.p t) (P.v t) * moment M P Y Z t +
       (thirdGM M * J M (P.x t) / weight M *
        (P.x t * (P.x t^2 - 3*P.x t + 3)/(1-P.x t)^3)) * Y t)) t := by
  have hi := Ioo_subset_Icc_self ht
  convert! ((H.lever_deriv hi).mul (R.dz t ht)).add
    (((H.slope_deriv hi).mul (H.dp t hi)).mul (R.dy t ht)) using 1
  simp only [Pi.mul_apply,moment]
  rw [← moment_eq M (H.inside _ hi)]
  ring

lemma tilt_rate (R : Response M P T Y Z) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (tilt M P Y)
      (-(P.rate t * lever M (P.x 0) * moment M P Y Z t) / lever M (P.x t) ^ 2) t := by
  have hi := Ioo_subset_Icc_self ht
  convert! ((R.dy _ ht).const_mul (lever M (P.x 0))).div (H.lever_deriv hi)
    (lever_pos M (H.inside _ hi)).ne' using 1
  unfold moment
  ring

lemma impulse_rate (R : Response M P T Y Z) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (impulse M P Y Z)
      (thirdGM M * lever M (P.x 0) * Y t / P.r t *
        (P.x t * (P.x t^2 - 3*P.x t + 3)/(1-P.x t)^3) / P.x 0 ^ 3) t := by
  have hi := Ioo_subset_Icc_self ht
  have hr := H.rp _ hi
  have hw := weight_pos M
  have ha := H.small
  have hs := sqrt_pos.mpr hr
  have hj := J_pos M (P.x t)
  convert! (((H.root hi).mul (H.moment_deriv R ht)).div
    (H.j_deriv hi) hj.ne').mul_const (weight M * lever M (P.x 0) / P.x 0 ^ 3) using 1
  simp only [Pi.mul_apply,H.freq _ hi,drift]
  field_simp
  ring

end EndFall

end ThreeBody.Release.EndGap
