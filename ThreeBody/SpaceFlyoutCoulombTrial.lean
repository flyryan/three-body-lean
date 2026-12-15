module

public import ThreeBody.SpaceFlyoutCoulombExpansion

/-! # Differentiating an averaged approximation in the corrected time -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
def trial (M : Masses) (W C : E) (Z Y : ℝ → E) (t : ℝ) : E :=
  ((epoch M W t)^2)⁻¹ • C + ((epoch M W t)^3)⁻¹ • Z t +
    ((epoch M W t)^4)⁻¹ • Y t

def gradient (u v : ℝ) (C x a y b : E) : E :=
  (-2/u^3*v) • C + ((u^3)⁻¹ • a + (-3/u^4*v) • x) +
    ((u^4)⁻¹ • b + (-4/u^5*v) • y)

lemma trial_deriv (C : E) (ht : 0 < t) (hu : 0 < epoch M W t)
    (hz : HasDerivAt Z x t) (hy : HasDerivAt Y y t) :
    HasDerivAt (trial M W C Z Y) (gradient (epoch M W t) (1+shift M W/t)
      C (Z t) x (Y t) y) t := by
  have he := epoch_rate M W ht
  have h₂ := (Average.square hu).comp t he
  have h₃ := (Average.cubic hu).comp t he
  have h₄ : HasDerivAt (fun t : ℝ => (t^4)⁻¹) (-4/(epoch M W t)^5)
      (epoch M W t) := by
    simpa using inv_power hu 4
  exact (((h₂.smul_const C).add (h₃.smul hz)).add ((h₄.comp t he).smul hy))

lemma gradient_scale {u : ℝ} (hu : 0 < u) (v : ℝ) (C x A y B : E) :
    u^4 • gradient u v C x A y B =
      (-2*u*v) • C + (u • A + (-3*v) • x) + (B + (-4*v/u) • y) := by
  unfold gradient
  simp only [smul_add,smul_smul]
  rw [show u^4*(-2/u^3*v)= -2*u*v by field_simp,
    show u^4*(u^3)⁻¹=u by field_simp,
    show u^4*(-3/u^4*v)= -3*v by field_simp,
    mul_inv_cancel₀ (pow_pos hu 4).ne',one_smul,show u^4*(-4/u^5*v)= -4*v/u by field_simp]

lemma gradient_cancel {u : ℝ} (hu : 0 < u) (q t : ℝ) (C x P y Q : E) :
    u^4 • gradient u (1+q/t) C x (P+(2:ℝ) • C) y (Q+(2*q) • C+(3:ℝ) • x) =
      u • P + Q + (2*q*(1-u/t)) • C + (-3*q/t) • x +
        (-4*(1+q/t)/u) • y := by
  rw [gradient_scale hu]
  simp only [div_eq_mul_inv]
  module

end Tidal.LongRange

end ThreeBody.Space
