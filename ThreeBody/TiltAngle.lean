module

public import ThreeBody.TiltGravity

/-! # From the cotangent equation to sine and cosine without an angle branch -/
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

def sinMap (z : ℝ) := 1 / √(1+z^2)
def cosMap (z : ℝ) := z * sinMap z

lemma sin_deriv (z : ℝ) : HasDerivAt sinMap (-cosMap z * sinMap z ^ 2) z := by
  have hp : 0 < 1+z^2 := by positivity
  have hs := sqrt_pos.mpr hp
  convert! (hasDerivAt_const z (1:ℝ)).div ((((hasDerivAt_id' z).pow 2).const_add 1).sqrt
    hp.ne') hs.ne' using 1
  unfold cosMap sinMap
  norm_num
  field_simp

lemma cos_deriv (z : ℝ) : HasDerivAt cosMap (sinMap z ^ 3) z := by
  have hp : 0 < 1+z^2 := by positivity
  have hs := sqrt_pos.mpr hp
  convert! (hasDerivAt_id' z).mul (sin_deriv z) using 1
  unfold cosMap sinMap
  field_simp
  rw [sq_sqrt hp.le]
  ring

lemma cotangent (M : Masses) (hq : triangle Q) :
    Axis.offset M Q = cosine M Q / sine M Q := by
  have hx := inner_pos hq
  have hy := outer_pos M hq
  unfold Axis.offset shear cosine sine
  field_simp

lemma sin_eq (M : Masses) (hq : triangle Q) :
    sinMap (Axis.offset M Q) = sine M Q := by
  have hp := sine_pos M hq
  have he : 1 + Axis.offset M Q ^ 2 = 1 / sine M Q ^ 2 := by
    rw [cotangent M hq,div_pow]
    field_simp
    linarith only [angle M hq]
  rw [sinMap,he,Real.sqrt_div one_pos.le,Real.sqrt_one,Real.sqrt_sq hp.le,one_div_one_div]

lemma cos_eq (M : Masses) (hq : triangle Q) :
    cosMap (Axis.offset M Q) = cosine M Q := by
  rw [cosMap,sin_eq M hq,cotangent M hq,div_mul_cancel₀ _ (sine_pos M hq).ne']

lemma spin_rate (M : Masses) (hq : triangle Q) (V : Bodies E) :
    sine M Q ^ 2 * Axis.slope M Q V =
      impulse M Q V * (1 / ‖x Q‖^2 + recoil M Q) := by
  have ha := Axis.positive M hq
  have hx := inner_pos hq
  have hy := outer_pos M hq
  rw [sine,div_pow,sq_sqrt ha.le,Axis.slope,recoil]
  field_simp

lemma direction_deriv (H : FirstContact M T q v) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun u => cosine M (q u))
      (impulse M (q t) (v t) * sine M (q t) * (1 / ‖x (q t)‖^2 + recoil M (q t))) t ∧
    HasDerivAt (fun u => sine M (q u))
      (-(impulse M (q t) (v t)) * cosine M (q t) * (1 / ‖x (q t)‖^2 + recoil M (q t))) t := by
  have he := (H.toContact.segment.equations ht).1
  have hq := H.rank t (Ioo_subset_Ico_self ht)
  have hc := (cos_deriv _).comp t he
  have hs := (sin_deriv _).comp t he
  rw [sin_eq M hq] at hc
  rw [cos_eq M hq,sin_eq M hq] at hs
  constructor
  · rw [mul_right_comm,← spin_rate M hq,mul_right_comm,← pow_succ]
    apply hc.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact (cos_eq M (H.rank _ (Ioo_subset_Ico_self hu))).symm
  have hi := spin_rate M hq (v t)
  rw [show -(impulse M (q t) (v t)) * cosine M (q t) * (1 / ‖x (q t)‖^2 + recoil M (q t)) =
      -cosine M (q t) * sine M (q t)^2 * Axis.slope M (q t) (v t) by
      linear_combination cosine M (q t) * hi]
  apply hs.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
  exact (sin_eq M (H.rank _ (Ioo_subset_Ico_self hu))).symm

end Far

end ThreeBody.Release
