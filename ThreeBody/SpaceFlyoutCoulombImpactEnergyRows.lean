module

public import ThreeBody.SpaceFlyoutCoulombImpactEnergySigns

/-! # Reading the inner energy and speed without prescribing either -/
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
namespace PairEnergy

/-- Centered inertia at the contact and the even coefficients
remove the possible inner-energy sign change when both octupoles vanish. -/
theorem resolve {I Λ p₀ p₂ z₁ z₂ V₁ V₂ y₁ y₂ g₀ w₀ r₀ : ℝ}
    {J₁ J₂ : Coeff}
    (u₁ : Readout J₁ I Λ z₁ p₀ y₁ V₁ a g₀ h w₀ r₀)
    (u₂ : Readout J₂ I Λ z₂ p₂ y₂ V₂ b g₀ h w₀ r₀)
    (hI : 0<I) (hΛ : 0<Λ) (h₀ : 0<h) (hg : h≤g₀) (hr : 0<r₀)
    (f₁ : third h w₀ z₁=0) (f₂ : third h w₀ z₂=0)
    (m₀ : ∀ k≤12, J₁ k=J₂ k) (m₁ : 12*h≤11*g₀ ∨ J₁ 14=J₂ 14) :
    a=b ∧ V₁=V₂ := by
  have h₃ := (u₁.row3.symm.trans (m₀ 3 (by decide))).trans u₂.row3
  have hp := mul_left_cancel₀ (show 2*I≠0 by positivity) h₃
  subst p₂
  have h6 := (u₁.row6.symm.trans (m₀ 6 (by decide))).trans u₂.row6
  have h8 := (u₁.row8.symm.trans (m₀ 8 (by decide))).trans u₂.row8
  have h10 := (u₁.row10.symm.trans (m₀ 10 (by decide))).trans u₂.row10
  have h12 := (u₁.row12.symm.trans (m₀ 12 (by decide))).trans u₂.row12
  have h14 := m₁.imp_right (fun he => (u₁.row14.symm.trans he).trans u₂.row14)
  rw [f₁,f₂] at h12 h14
  have hs : a^2=b^2 := mul_left_cancel₀ hΛ.ne' (by linarith only [h8])
  suffices he : a=b by
    rw [he] at h6
    exact ⟨he,sub_left_inj.mp (mul_left_cancel₀ hI.ne' (add_right_cancel h6))⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hab|hab
  · exact hab
  rcases lt_trichotomy 0 a with hpos|hz|hneg
  · have hu : b= -a := by linarith
    rw [hu] at h6 h10 h12 h14
    exact (impossible hΛ h₀ hg hr hpos h6 h10 h12 h14).elim
  · linarith
  · have hb : 0<b := by linarith
    rw [hab] at h6 h10 h12 h14
    exact (impossible hΛ h₀ hg hr hb h6.symm h10.symm h12.symm (h14.imp_right Eq.symm)).elim

end PairEnergy

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
