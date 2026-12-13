module

public import ThreeBody.FlyRates

/-! # Energy and the constraint on the lifted velocity -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

def energy (p : Phase) := innerEnergy p + ‖speed p‖^2 / 3 - ‖minus p‖⁻¹ - ‖plus p‖⁻¹
def defect (p : Phase) := ‖rate p‖^2 - innerEnergy p * length p

lemma reciprocal {q : ℝ → ℂ} {w : ℂ} (hd : HasDerivAt q w t) (hp : 0 < ‖q t‖) :
    HasDerivAt (fun u => ‖q u‖⁻¹) (-⟪w,pull (q t)⟫) t := by
  have hh := hd.norm_sq.sqrt (sq_pos_of_pos hp).ne'
  simp only [Real.sqrt_sq (norm_nonneg _)] at hh
  convert! hh.inv hp.ne' using 1
  rw [pull,real_inner_smul_right,real_inner_comm]
  field_simp

lemma turn_inner (u v w : ℂ) : ⟪v,conj u * w⟫ = ⟪u*v,w⟫ := by
  simp only [Complex.inner,map_mul,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

lemma rate_inner (p : Phase) : ⟪rate p,bend p⟫ =
    innerEnergy p * ⟪root p,rate p⟫ + length p * ⟪flowBase p,tide p⟫ := by
  rw [bend,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    turn_inner,real_inner_comm (root p) (rate p)]
  rfl

namespace Run
variable {z : ℝ → Phase} (H : Run z T)
include H

lemma energy_derivative (ht : t ∈ Icc 0 T) : HasDerivAt (energy ∘ z) 0 t := by
  have hm := reciprocal (H.dminus ht) (H.valid ht).1
  have hp := reciprocal (H.dplus ht) (H.valid ht).2
  convert! (((H.dh ht).add ((H.dv ht).norm_sq.div_const 3)).sub hm).sub hp using 1
  simp only [Function.comp_apply,change,tide,gravity,inner_add_left,inner_sub_left,
    real_inner_smul_left,real_inner_smul_right,inner_add_right,inner_sub_right]
  ring

theorem energy_eq (ht : t ∈ Icc 0 T) : energy (z t) = energy (z 0) :=
  keep (f := energy ∘ z) (fun _ h => H.energy_derivative (Icc_subset_Icc_right ht.2 h)) ht.1

lemma defect_derivative (ht : t ∈ Icc 0 T) : HasDerivAt (defect ∘ z) 0 t := by
  convert! (H.dw ht).norm_sq.sub ((H.dh ht).mul (H.dl ht)) using 1
  simp only [Function.comp_apply,rate_inner,change]
  ring

theorem defect_eq (ht : t ∈ Icc 0 T) : defect (z t) = defect (z 0) :=
  keep (f := defect ∘ z) (fun _ h => H.defect_derivative (Icc_subset_Icc_right ht.2 h)) ht.1

end Run

end ThreeBody.Release.Escape.Lift
