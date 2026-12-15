module

public import ThreeBody.SpaceFlyoutCoulombShiftPoint

/-! # Strict ordering of secants of the inverse square-root function -/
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
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace Echo
variable {z₁ z₂ p q p₀ q₀ p₁ p₂ v₁ v₂ : ℝ → ℝ}
  {k k₁ k₂ b₁ b₂ x₁ x₂ y₁ y₂ σ τ η ε δ h u l β α C₀ : ℝ}
  {w₀ : ℕ → ℝ}
def factor (x d : ℝ) := √x * √(x+d) * (√x+√(x+d))

lemma factor_pos (hx : 0 < x₁) (hd : 0 < x₁+a) : 0 < factor x₁ a :=
  mul_pos (mul_pos (Real.sqrt_pos.mpr hx) (Real.sqrt_pos.mpr hd))
    (add_pos (Real.sqrt_pos.mpr hx) (Real.sqrt_pos.mpr hd))

lemma secant (b k : ℝ) (hx : 0 < x₁) (hd : 0 < x₁+a) :
    curve b k x₁ - curve b k (x₁+a) = k/factor x₁ a*a := by
  have hh := Real.sqrt_pos.mpr hx
  have hy := Real.sqrt_pos.mpr hd
  have hz := add_pos hh hy
  rw [curve,curve,factor,add_sub_add_left_eq_sub]
  field_simp
  nlinarith only [congrArg (fun x => k*x) (Real.sq_sqrt hx.le),
    congrArg (fun x => k*x) (Real.sq_sqrt hd.le)]

lemma diagonal (hxy : x₁ < x₂)
    (ha : 0 < x₁+a) (hab : a < b) :
    √(x₂+b)-√(x₂+a) < √(x₁+b)-√(x₁+a) := by
  have hb : 0 < x₁+b := by linarith
  have hc : 0 < x₂+a := by linarith
  have hd : 0 < x₂+b := by linarith
  have hu := Real.sqrt_lt_sqrt ha.le (show x₁+a<x₂+a by linarith)
  have hv := Real.sqrt_lt_sqrt hb.le (show x₁+b<x₂+b by linarith)
  have hw := Real.sqrt_lt_sqrt hc.le (show x₂+a<x₂+b by linarith)
  have he := mul_lt_mul_of_pos_left (add_lt_add hu hv) (sub_pos.mpr hw)
  apply lt_of_mul_lt_mul_right _ (add_nonneg (Real.sqrt_nonneg (x₁+a))
    (Real.sqrt_nonneg (x₁+b)))
  nlinarith only [he,Real.sq_sqrt ha.le,Real.sq_sqrt hb.le,
    Real.sq_sqrt hc.le,Real.sq_sqrt hd.le]

lemma diagonal_cross {x y p q : ℝ} (hx : 0 < x) (hxy : x < y)
    (hq : y < q) (hs : q-y < p-x) : x*q < p*y := by
  have h := (mul_lt_mul_of_pos_left hs hx).trans
    (mul_lt_mul_of_pos_right hxy ((sub_pos.mpr hq).trans hs))
  linarith only [h]

lemma factor_strict (hx : 0 < x₁) (hxy : x₁ < x₂)
    (ha : 0 < x₁+a) (hab : a < b) :
    factor x₁ a * factor x₂ b < factor x₁ b * factor x₂ a := by
  have hc : 0 < x₂+a := by linarith
  have hy := hx.trans hxy
  have hb : 0 < x₁+b := by linarith
  have hd : 0 < x₂+b := by linarith
  have hi := Real.sqrt_lt_sqrt hx.le hxy
  have h₁ := Real.sqrt_lt_sqrt ha.le (show x₁+a<x₂+a by linarith)
  have h₂ := Real.sqrt_lt_sqrt hc.le (show x₂+a<x₂+b by linarith)
  have he := diagonal hxy ha hab
  have h₃ := diagonal_cross (Real.sqrt_pos.mpr ha) h₁ h₂ he
  have h₄ := diagonal_cross (p:=√x₁+√(x₁+b)) (add_pos (Real.sqrt_pos.mpr hx) (Real.sqrt_pos.mpr ha))
    (add_lt_add hi h₁) (add_lt_add_right h₂ (√x₂)) (by linarith only [he])
  have h₅ := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h₃ (by positivity : 0 < √x₁))
    (by positivity : 0 < √x₂)
  have h₆ := mul_lt_mul h₅ h₄.le (by positivity) (by positivity)
  unfold factor
  linarith only [h₆]

end Echo

end Tidal.LongRange

end ThreeBody.Space
