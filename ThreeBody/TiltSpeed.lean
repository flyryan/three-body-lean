module

public import ThreeBody.TiltAngle

/-! # Radial and angular speeds for a moving close pair -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

namespace Far
open Axis
variable {a b c d e h k u l n j z : ℝ} {ι : Type*} {L : Filter ι}

lemma radial_force (M : Masses) (hq : triangle Q) (he : 0 < e) :
    -⟪x (M.accel Q),x Q⟫ =
      strength M / ‖x Q‖ + e^3 * radialCoeff M e Q * ‖x Q‖^2 := by
  have hx := inner_pos hq
  rw [Axis.accel,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    real_inner_smul_left,real_inner_comm (x Q) (y M Q),dot_eq M hq,radialCoeff]
  have ha := along_scale M hq he
  have hb := force_scale M hq he
  rw [show Axis.along M Q = -(strength M / ‖x Q‖^3 +
      e^3 * directPart M (e*left Q) (e*right Q)) from neg_eq_iff_eq_neg.mp ha,
    show Axis.force M Q * (‖x Q‖ * ‖y M Q‖ * cosine M Q) =
      (Axis.force M Q * ‖y M Q‖) * ‖x Q‖ * cosine M Q by ring,hb]
  field_simp
  ring

lemma gap_deriv (H : FirstContact M T q v) (ht : t ∈ Ico 0 T) :
    HasDerivAt (fun u => ‖x (q u)‖) (-inward (q t) (v t)) t := by
  have hx := inner_pos (H.rank _ ht)
  have hd := ((axes_deriv M (H.speed _ ht)).1.norm_sq).sqrt (sq_pos_of_pos hx).ne'
  simp only [Real.sqrt_sq (norm_nonneg _),real_inner_comm (x (v t)) (x (q t))] at hd
  convert! hd using 1
  unfold inward
  field_simp

lemma radial_deriv (H : FirstContact M T q v) (he : 0 < e) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun u => inward (q u) (v u))
      (strength M / ‖x (q t)‖^2 - impulse M (q t) (v t)^2 / ‖x (q t)‖^3 +
        e^3 * radialCoeff M e (q t) * ‖x (q t)‖) t := by
  have hi := Ioo_subset_Ico_self ht
  have hx := inner_pos (H.rank _ hi)
  have hd := (axes_deriv M (H.speed _ hi)).1
  have hv := (axes_deriv M (H.newton _ hi)).1
  have hp := impulse_sq (H.rank _ hi) (H.toContact.segment.spin _ ht)
  convert! ((hv.inner ℝ hd).neg.div (gap_deriv H hi) hx.ne') using 1
  simp only [Pi.neg_apply,real_inner_self_eq_norm_sq,neg_add,
    radial_force M (H.rank _ hi) he,inward]
  field_simp
  linear_combination -hp

lemma speed_estimate (H : FirstContact M T q v) (ht : t ∈ Ioo 0 T)
    (ha : ‖x (q t)‖ ≤ left (q t)) (hb : ‖x (q t)‖ ≤ right (q t)) :
    ‖x (q t)‖ * inward (q t) (v t) ^ 2 ≤ 2 * allForces M / pairWeight M ∧
    impulse M (q t) (v t) ^ 2 ≤ 2 * allForces M / pairWeight M * ‖x (q t)‖ := by
  have hx := inner_pos (H.rank _ (Ioo_subset_Ico_self ht))
  have hi := impulse_sq (H.rank _ (Ioo_subset_Ico_self ht)) (H.toContact.segment.spin _ ht)
  have hw := weight_pos M
  have hs := (H.toContact.truncate ht).speed_limit (right_mem_Icc.mpr ht.1.le)
    (pow_le_pow_left₀ hx.le ha 2) (pow_le_pow_left₀ hx.le hb 2)
  have hd := (mul_le_mul_of_nonneg_right (pair_lower M (v t)) hx.le).trans hs
  have hh : ‖x (q t)‖^2 * ‖x (v t)‖^2 ≤ 2 * allForces M / pairWeight M * ‖x (q t)‖ := by
    field_simp
    linarith only [hd]
  rw [← hi] at hh
  refine ⟨?_,(le_add_of_nonneg_right (sq_nonneg _)).trans hh⟩
  rw [inward,div_pow,neg_sq]
  rw [div_eq_mul_inv,← mul_assoc]
  have hp := (le_add_of_nonneg_left (sq_nonneg _)).trans hh
  apply (mul_le_mul_iff_left₀ hx).mp
  field_simp
  field_simp at hp
  linarith only [hp]

end Far

end ThreeBody.Release
