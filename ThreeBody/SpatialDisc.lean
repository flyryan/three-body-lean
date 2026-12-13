module

public import ThreeBody.SpatialSphere
public import ThreeBody.SpaceRecurrence
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # A logarithmic map from the unit disk into the strip of analyticity -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {v w₁ : ℝ → Sphere} {u b d : ℝ} {B A : Sphere}

variable {ξ : ℂ} {δ : ℝ}

def fraction (ξ : ℂ) := (1+ξ)/(1-ξ)
def toStrip (δ : ℝ) (ξ : ℂ) := ((δ:ℂ)/2) * Complex.log (fraction ξ)

lemma disc_right (h : ‖ξ‖ < 1) : 1-ξ ≠ 0 := by
  intro he
  rw [←sub_eq_zero.mp he,norm_one] at h
  exact lt_irrefl _ h

lemma disc_left (h : ‖ξ‖ < 1) : 1+ξ ≠ 0 := by
  simpa only [sub_neg_eq_add] using disc_right (ξ := -ξ) (by rwa [norm_neg])

lemma fraction_re (ξ : ℂ) :
    (fraction ξ).re = (1 - ‖ξ‖^2) / Complex.normSq (1-ξ) := by
  rw [fraction,Complex.div_re,←add_div,Complex.sq_norm,Complex.normSq_apply ξ]
  simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.one_re,
    Complex.one_im]
  ring

lemma fraction_pos (h : ‖ξ‖ < 1) : 0 < (fraction ξ).re := by
  rw [fraction_re,Complex.normSq_eq_norm_sq]
  exact div_pos (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) h (by decide)))
    (pow_pos (norm_pos_iff.mpr (disc_right h)) _)

lemma toStrip_in (hd : 0 < δ) (h : ‖ξ‖ < 1) : |(toStrip δ ξ).im| < δ := by
  have ha := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (fraction_pos h))
  have hb : |(fraction ξ).arg| < 2 := ha.trans (by linarith only [Real.pi_lt_four])
  rw [toStrip,show (δ:ℂ)/2 = ((δ/2:ℝ):ℂ) by push_cast; rfl,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,Complex.log_im,abs_mul,
    abs_of_pos (by positivity : 0 < δ/2)]
  nlinarith only [mul_lt_mul_of_pos_left hb hd]

lemma toStrip_zero (δ : ℝ) : toStrip δ 0 = 0 := by simp [toStrip,fraction]

lemma toStrip_deriv (δ : ℝ) (h : ‖ξ‖ < 1) :
    HasDerivAt (toStrip δ) ((δ:ℂ) / (1 - ξ^2)) ξ := by
  have hn := disc_right h
  have hp := disc_left h
  have hr := ((hasDerivAt_id' ξ).const_add 1).div ((hasDerivAt_id' ξ).const_sub 1) hn
  have hd := (Complex.hasDerivAt_log
    (Complex.mem_slitPlane_iff.mpr (Or.inl (fraction_pos h)))).comp ξ hr
  convert! hd.const_mul ((δ:ℂ)/2) using 1
  rw [fraction,show 1-ξ^2 = (1+ξ)*(1-ξ) by ring]
  field_simp
  ring

end ThreeBody.Space
