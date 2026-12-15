module

public import ThreeBody.SpaceFlyoutCoulombSlopes

/-! # Two distinct changes in squared size force the same scale and constant term -/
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
lemma factor_eq (hx : 0 < x₁) (hy : 0 < x₂)
    (ha : 0 < x₁+a) (hb : 0 < x₂+a) (hn : a ≠ 0)
    (h₀ : curve b₁ k₁ x₁ = curve b₂ k₂ x₂)
    (h₁ : curve b₁ k₁ (x₁+a) = curve b₂ k₂ (x₂+a)) :
    k₁*factor x₂ a = k₂*factor x₁ a := by
  have he := congrArg₂ (·-·) h₀ h₁
  rw [secant _ _ hx ha,secant _ _ hy hb] at he
  exact (div_eq_div_iff (factor_pos hx ha).ne' (factor_pos hy hb).ne').mp
    (mul_right_cancel₀ hn he)

lemma scale_eq (hx : 0 < x₁) (hy : 0 < x₂) (hk : 0 < k₂)
    (ha : 0 < x₁+a) (hb : 0 < x₂+a) (hab : a < b)
    (h₁ : k₁*factor x₂ a = k₂*factor x₁ a)
    (h₂ : k₁*factor x₂ b = k₂*factor x₁ b) : x₁ = x₂ := by
  have he : factor x₁ a * factor x₂ b = factor x₁ b * factor x₂ a := by
    apply mul_left_cancel₀ hk.ne'
    rw [←mul_assoc,←mul_assoc,←h₁,←h₂]
    ring
  rcases lt_trichotomy x₁ x₂ with h|h|h
  · exact ((factor_strict hx h ha hab).ne he).elim
  · exact h
  exact ((factor_strict hy h hb hab).ne (by rw [mul_comm,←he,mul_comm (factor x₁ a)])).elim

lemma recover (hx : 0 < x₁) (hy : 0 < x₂) (hk : 0 < k₂)
    (ha : 0 < x₁+a) (hb : 0 < x₂+a) (hn : a ≠ 0)
    (ha' : 0 < x₁+b) (hb' : 0 < x₂+b) (hn' : b ≠ 0) (hab : a ≠ b)
    (h₀ : curve b₁ k₁ x₁ = curve b₂ k₂ x₂)
    (h₁ : curve b₁ k₁ (x₁+a) = curve b₂ k₂ (x₂+a))
    (h₂ : curve b₁ k₁ (x₁+b) = curve b₂ k₂ (x₂+b)) :
    x₁ = x₂ ∧ k₁ = k₂ ∧ b₁ = b₂ := by
  have hh := factor_eq hx hy ha hb hn h₀ h₁
  have hh' := factor_eq hx hy ha' hb' hn' h₀ h₂
  have he : x₁ = x₂ := (lt_or_gt_of_ne hab).elim
    (fun h => scale_eq hx hy hk ha hb h hh hh')
    (fun h => scale_eq hx hy hk ha' hb' h hh' hh)
  subst x₂
  have hi := mul_right_cancel₀ (factor_pos hx ha).ne' hh
  subst k₂
  exact ⟨rfl,rfl,add_right_cancel h₀⟩

end Echo

end Tidal.LongRange

end ThreeBody.Space
