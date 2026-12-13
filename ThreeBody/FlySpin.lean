module

public import ThreeBody.FlyInvariants

/-! # Conservation of signed angular momentum even at zero inner separation -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

def area (u v : ℂ) := u.re * v.im - u.im * v.re
def spin (p : Phase) := area (root p) (rate p) + 2/3 * area (outer p) (speed p)

lemma real_deriv {f : ℝ → ℂ} {v : ℂ} (hd : HasDerivAt f v t) :
    HasDerivAt (fun s => (f s).re) v.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd

lemma imag_deriv {f : ℝ → ℂ} {v : ℂ} (hd : HasDerivAt f v t) :
    HasDerivAt (fun s => (f s).im) v.im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd

lemma area_deriv {f g : ℝ → ℂ} {v w : ℂ} (hf : HasDerivAt f v t) (hg : HasDerivAt g w t) :
    HasDerivAt (fun s => area (f s) (g s)) (area v (g t) + area (f t) w) t := by
  convert! ((real_deriv hf).mul (imag_deriv hg)).sub
    ((imag_deriv hf).mul (real_deriv hg)) using 1
  unfold area
  ring

lemma area_scale (u v : ℂ) (c : ℝ) : area u (c • v) = c * area u v := by
  simp [area,Complex.real_smul]
  ring

lemma area_tide (p : Phase) : area (root p) (bend p) = length p * area (base p) (tide p) := by
  simp [area,bend,base,pow_two,Complex.real_smul]
  ring

lemma cancellation (p : Phase) :
    area (base p) (tide p) + 2/3 * area (outer p) (gravity p) = 0 := by
  simp only [area,tide,gravity,pull,minus,plus,Complex.real_smul,Complex.re_ofReal_mul,
    Complex.im_ofReal_mul,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
  ring

namespace Run
variable {z : ℝ → Phase} (H : Run z T)
include H

lemma spin_derivative (ht : t ∈ Icc 0 T) : HasDerivAt (spin ∘ z) 0 t := by
  convert! (area_deriv (H.du ht) (H.dw ht)).add
    ((area_deriv (H.dy ht) (H.dv ht)).const_mul (2/3)) using 1
  have h₁ (v : ℂ) : area v v = 0 := by unfold area; ring
  have h₂ (c : ℝ) (v : ℂ) : area (c • v) v = 0 := by simp [area,Complex.real_smul]; ring
  simp only [Function.comp_apply,h₁,h₂,area_tide,area_scale]
  linear_combination -length (z t) * cancellation (z t)

theorem spin_eq (ht : t ∈ Icc 0 T) : spin (z t) = spin (z 0) :=
  keep (f := spin ∘ z) (fun _ h => H.spin_derivative (Icc_subset_Icc_right ht.2 h)) ht.1

end Run

end ThreeBody.Release.Escape.Lift
