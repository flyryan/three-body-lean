module

public import ThreeBody.SpaceFlyoutCoulombImpactGentle

/-! # A bound on variations of the second divided difference -/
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

namespace Gentle
variable (hp : Gentle τ ρ p a) (hq : Gentle τ ρ q b) (hh : Gentle τ ρ p₁ s)
  (ht : Gentle τ ρ q₁ u) (ha : 0 < a) (hb : 0 < b)
include hp hq hh ht ha hb
lemma incline :
    Gentle τ ρ (fun t => tilt (p t) (q t) (p₁ t) (q₁ t)) (tilt a b s u) :=
  (((fixed τ ρ 2).mul hh).add ht).div (hp.add hq) (add_pos ha hb)

lemma curveQ :
    Gentle τ ρ (fun t => curlQ (p t) (q t) (p₁ t) (q₁ t)) (curlQ a b s u) := by
  have hm := (incline hp hq hh ht ha hb).pow 2
  have hr := ((((fixed τ ρ 3).mul (hp.pow 2)).add (((fixed τ ρ 2).mul hp).mul hq)).add
    (hq.pow 2)).div ((hq.pow 4).mul (hp.pow 3)) (by positivity)
  exact (hm.mul hr).sub (((fixed τ ρ 3).mul ((fixed τ ρ 1).sub hm)).div
    ((fixed τ ρ 2).mul (hq.pow 5)) (by positivity))

lemma curveF :
    Gentle τ ρ (fun t => curlF (p t) (q t) (p₁ t) (q₁ t)) (curlF a b s u) := by
  have hm := (fixed τ ρ (-1)).mul (incline hp hq hh ht ha hb)
  have he := hm.mul ((((hp.pow 2).add (hp.mul hq)).add (hq.pow 2)).div
    ((hp.pow 3).mul (hq.pow 3)) (by positivity))
  simpa only [neg_one_mul,curlF] using he

end Gentle

lemma inner_bend (x d : E) (hd : ‖d‖=1) (u : ℝ) :
    ⟪d,bend x d u⟫ =
      curlQ ‖x+u • d‖ ‖x‖ ⟪x,d⟫ u*⟪x,d⟫ + curlF ‖x+u • d‖ ‖x‖ ⟪x,d⟫ u := by
  rw [bend,inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    hd,real_inner_comm x d,one_pow,mul_one]

end Impact

end Tidal.LongRange

end ThreeBody.Space
