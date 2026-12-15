module

public import ThreeBody.SpatialSmoothQuotients

/-! # The derivative of a secant and its error from a common linear model -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Variation

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x y v : X} {w η ε δ B K L M R : ℝ} {F : X → X} {z : ℝ → ℝ → X}
  {k l b T s t : ℝ}
variable {p q : ℝ × ℝ} {A : X →L[ℝ] X}

def flowQuot (z : ℝ → ℝ → X) (p : ℝ × ℝ) (s : ℝ) : X :=
  quot (fun a => z a s) p
def rateQuot (F : X → X) (z : ℝ → ℝ → X) (p : ℝ × ℝ) (s : ℝ) : X :=
  quot (fun a => F (z a s)) p

lemma flow_rate (h₁ : Solves F (z p.1) T) (h₂ : Solves F (z p.2) T)
    (ht : t ∈ Icc 0 T) :
    HasDerivAt (flowQuot z p) (rateQuot F z p t) t :=
  ((h₁ _ ht).sub (h₂ _ ht)).const_smul _

lemma rate_error (p : ℝ × ℝ)
    (h : ‖F (z p.1 t)-F (z p.2 t)-A (z p.1 t-z p.2 t)‖ ≤ η*‖z p.1 t-z p.2 t‖) :
    ‖rateQuot F z p t - A (flowQuot z p t)‖ ≤ η * ‖flowQuot z p t‖ := by
  simp only [rateQuot,flowQuot,quot,map_smul,←smul_sub,norm_smul]
  rw [mul_left_comm η]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

lemma compare_rates (hK : ‖A‖ ≤ K)
    (hp : ‖rateQuot F z p t - A (flowQuot z p t)‖ ≤ η)
    (hq : ‖rateQuot F z q t - A (flowQuot z q t)‖ ≤ η) :
    ‖rateQuot F z p t-rateQuot F z q t‖ ≤ K * ‖flowQuot z p t - flowQuot z q t‖ + 2*η := by
  have hh := (A.le_opNorm (flowQuot z p t-flowQuot z q t)).trans
    (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
  rw [map_sub] at hh
  have he := norm_sub_le_norm_sub_add_norm_sub (rateQuot F z p t)
    (A (flowQuot z p t)) (rateQuot F z q t)
  have hi := norm_sub_le_norm_sub_add_norm_sub (A (flowQuot z p t))
    (A (flowQuot z q t)) (rateQuot F z q t)
  rw [norm_sub_rev] at hq
  linarith only [he,hi,hp,hq,hh]

end Tidal.Shooting.Slow.Variation

end ThreeBody.Space
