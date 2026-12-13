module

public import ThreeBody.SpatialMeter

/-! # Transporting a complete trajectory onto the unit sphere -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {v w₁ : ℝ → Sphere} {u b d : ℝ} {B A : Sphere}

lemma dot_right (a : ℝ) (p q : Phase) : dot p (a • q) = a * dot p q := by
  simpa only [one_smul,one_mul] using dot_smul 1 a p q

lemma scaled_field (M : Masses) (e T : ℝ) (hp : 0 < R p) :
    scaleRate M e p T • n M e (pack p T) = height p T • flow M e p := by
  rw [n_pack M e T hp,smul_comm (scaleRate M e p T) (height p T),
    smul_smul (scaleRate M e p T),scaleRate_mul _ _ _ hp,flow]

lemma scaled_time (M : Masses) (e T : ℝ) (hp : 0 < R p) :
    scaleRate M e p T * ell (pack p T) = height p T * tick M e p := by
  rw [ell_pack,mul_left_comm,←mul_assoc (scaleRate M e p T),scaleRate_mul _ _ _ hp,tick]

lemma scaled_chi (M : Masses) (e : ℝ) (B : Sphere) (k : ℝ) :
    k * chi M e B = dot B.1 (k • n M e B) + B.2.1 * (k * ell B) := by
  rw [dot_right,chi]
  ring

lemma scaled_sphere (M : Masses) (e : ℝ) (B : Sphere) (k : ℝ) :
    k • sphereField M e B =
    (k • n M e B - (k * chi M e B) • B.1, k * ell B - (k * chi M e B) * B.2.1,
      -(k * chi M e B) * B.2.2) := by
  simp only [sphereField,Prod.smul_mk,smul_sub,smul_smul,smul_eq_mul,mul_sub,mul_neg,mul_assoc,
    neg_mul]

set_option maxHeartbeats 600000 in
theorem Run.curve_deriv (H : Run M e z) (u : ℝ) :
    HasDerivAt (curve M e z)
      (reading M e z u • sphereField M e (curve M e z u)) u := by
  have hp := (H.full u).1
  rw [scaled_sphere]
  unfold curve reading
  exact pack_rate (z := z) (t := clock M e z) (H.full u).2 (H.clock_deriv u)
    (scaled_field M e (clock M e z u) hp) (scaled_time M e (clock M e z u) hp)
    (scaled_chi M e (pack (z u) (clock M e z u)) (scaleRate M e (z u) (clock M e z u)))

lemma pack_R (hp : 0 < R p) (T : ℝ) : 0 < R (pack p T).1 := by
  rw [pack,R_smul]
  exact mul_pos (pow_pos (height_pos _ _) _) hp

lemma Run.curve_R (H : Run M e z) (u : ℝ) : 0 < R (curve M e z u).1 :=
  pack_R (H.full u).1 _

end ThreeBody.Space
