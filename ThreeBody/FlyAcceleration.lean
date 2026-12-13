module

public import ThreeBody.FlyOrdinary

/-! # The physical acceleration of the base, including the inverse-square term -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

variable {p : Phase}

lemma central (hp : 0 < length p) :
    (length p:ℂ) * pull (base p) = 1 / conj (root p) ^ 2 := by
  have hn := root_ne hp
  have hm : conj (root p) ≠ 0 := by simpa using hn
  rw [pull,base_norm,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow,← product,base]
  field_simp

lemma numerator (hf : defect p = 1) :
    2 * bend p * conj (root p) - 2 * rate p * conj (rate p) =
      -2 + (length p:ℂ) * (2*tide p) * conj (root p)^2 := by
  rw [mul_assoc 2 (rate p),speed_product hf,bend,Complex.real_smul,Complex.real_smul,
    ← product]
  ring

lemma lift_acceleration (hp : 0 < length p) (hf : defect p = 1) :
    (2 * bend p * conj (root p) - 2 * rate p * conj (rate p)) / conj (root p)^2 =
    length p • acceleration p := by
  have hn := root_ne hp
  have hm : conj (root p) ≠ 0 := by simpa using hn
  rw [numerator hf,add_div,mul_div_cancel_right₀ _ (pow_ne_zero _ hm),acceleration,
    Complex.real_smul,Complex.real_smul,Complex.ofReal_neg,Complex.ofReal_ofNat,
    show (-2:ℂ) / conj (root p)^2 = -2 * ((length p:ℂ) * pull (base p)) by
      rw [central hp];ring,tide,Complex.real_smul]
  push_cast
  ring

lemma conj_rate {x : ℝ → ℂ} {v : ℂ} (hx : HasDerivAt x v t) :
    HasDerivAt (fun s => conj (x s)) (conj v) t :=
  Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hx

lemma Run.velocity_deriv {z : ℝ → Phase} (H : Run z T) (ht : t ∈ Icc 0 T)
    (hp : 0 < length (z t)) (hf : defect (z t) = 1) :
    HasDerivAt (velocity ∘ z) (length (z t) • acceleration (z t)) t := by
  have hm : conj ((root ∘ z) t) ≠ 0 := by simpa using root_ne hp
  rw [← lift_acceleration hp hf]
  exact ((H.dw ht).const_mul 2).div (conj_rate (H.du ht)) hm

end ThreeBody.Release.Escape.Lift
