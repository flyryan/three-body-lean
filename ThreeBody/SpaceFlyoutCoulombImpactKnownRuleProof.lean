module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownRules

/-! # Eliminating two unknown velocities, including vanishing rows -/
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
open Flyout (innerMass outerMass inner_pos outer_pos)
open BoundedPair (binding binding_pos)
open RadialPhase (instant pairing)
open Detection (rho innerRadius outerRadius positive_gravity)
namespace Impact
variable {u h τ κ μ α β σ γ₀ η δ ι ω ε c₀ a₀ c₁ α₀ α₁ β₀ β₁ : ℝ}
  {q p q₁ p₁ ψ ρ ν ψ₁ F G φ : ℝ → ℝ}
  {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {Q' V' : Triple3} {z : ℝ → Phase}
variable {c₂ c₃ s₀ s₁ s₂ s₃ ξ ζ χ η₀ : ℝ}
open Flyout (left right)
open Multipole
namespace ContactSeries
namespace Resolution

namespace Narrow

def form (a b c p q : ℝ) := a*p*p+b*p*q+c*q*q

lemma both {u₀ v₀ U₀ V₀ k j : ℝ} (hk : 0<k) (hj : 0≤j)
    (hu : j*u₀+k*U₀=0) (hv : j*v₀+k*V₀=0) :
    U₀*u₀≤0 ∧ V₀*v₀≤0 ∧ U₀*v₀-V₀*u₀=0 := by
  refine ⟨?_,?_,?_⟩
  · apply nonpos_of_mul_nonpos_right _ hk
    linarith only [congrArg (· *u₀) hu,mul_nonneg hj (sq_nonneg u₀)]
  · apply nonpos_of_mul_nonpos_right _ hk
    linarith only [congrArg (· *v₀) hv,mul_nonneg hj (sq_nonneg v₀)]
  apply mul_left_cancel₀ hk.ne'
  linear_combination v₀*hu-u₀*hv

lemma transfer_form {a b c n₁ n₂ p q τ r : ℝ} (h : n₁*p+n₂*q=0)
    (e₀ : r+τ*form a b c p q=0) :
    (n₂^2*r+τ*p^2*form a b c n₂ (-n₁)=0) ∧ (n₁^2*r+τ*q^2*form a b c n₂ (-n₁)=0) := by
  unfold form at *
  constructor
  · linear_combination n₂^2*e₀+τ*(c*(p*n₁-q*n₂)-b*p*n₂)*h
  · linear_combination n₁^2*e₀+τ*(a*(q*n₂-p*n₁)-b*q*n₁)*h

lemma rules_of {l₁ l₂ n₁ n₂ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ p q τ : ℝ}
    (hτ : 0<τ) (hl : l₁*p+l₂*q=0) (hn : n₁*p+n₂*q=0)
    (ha : a₀+τ*form a₁ a₂ a₃ p q=0) (hb : b₀+τ*form b₁ b₂ b₃ p q=0) :
    Rule l₁ l₂ n₁ n₂ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ := by
  have ua := transfer_form hn ha
  have ub := transfer_form hn hb
  by_cases hp : p=0
  · by_cases hq : q=0
    · simp only [hp,hq,form,mul_zero,add_zero] at ha hb
      exact Or.inl ⟨ha,hb⟩
    right
    refine ⟨?_,both (mul_pos hτ (sq_pos_of_ne_zero hq)) (sq_nonneg n₁) ua.2 ub.2⟩
    apply mul_left_cancel₀ hq
    linear_combination l₁*hn-n₁*hl
  right
  refine ⟨?_,both (mul_pos hτ (sq_pos_of_ne_zero hp)) (sq_nonneg n₂) ua.1 ub.1⟩
  apply mul_left_cancel₀ hp
  linear_combination n₂*hl-l₂*hn

end Narrow

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
