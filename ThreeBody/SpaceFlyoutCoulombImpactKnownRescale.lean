module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownClock

/-! # Normalizing the reflected system without changing the zero tests -/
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

namespace Frame
variable {d₀ : Frame}

lemma warp_monomials (d₀ : Frame) (hb : b≠0) :
    (∀ z : ℝ, z*(d₀.warp b).p^2*(d₀.warp b).tau=z*d₀.p^2*d₀.tau) ∧
    (∀ z : ℝ, z*(d₀.warp b).q^2*(d₀.warp b).tau=z*d₀.q^2*d₀.tau) ∧
    (∀ z : ℝ, z*(d₀.warp b).p*(d₀.warp b).q*(d₀.warp b).tau=z*d₀.p*d₀.q*d₀.tau) := by
  refine ⟨?_,?_,?_⟩ <;> intro z₀ <;> simp only [tau,warp] <;> field_simp

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
lemma warp_eighteen (d₀ : Frame) (hb : b≠0) :
    (d₀.warp b).eq18=d₀.eq18 := by
  obtain ⟨h₁,h₂,h₃⟩ := d₀.warp_monomials hb
  simp only [eq18,h₁,h₂,h₃]
  rfl

lemma warp_sixteen (d₀ : Frame) (hb : b≠0) :
    (d₀.warp b).eq16=d₀.eq16 := by
  obtain ⟨h₁,h₂,_⟩ := d₀.warp_monomials hb
  simp only [eq16,h₁,h₂]
  rfl

theorem Levels.warped (h : d₀.Levels n) (j : d₀.Valid) (hb : b≠0) :
    (d₀.warp b).Levels n := by
  refine ⟨h.r12,h.r14,?_,(d₀.warp_sixteen hb).trans h.r16,?_,
    fun ht => (d₀.warp_eighteen hb).trans (h.r18 ht),?_⟩
  · have ht : (d₀.warp b).eq15=b^3*d₀.eq15 := by simp only [eq15,sqU,sqV,warp]; ring
    rw [ht,h.r15,mul_zero]
  · intro hn
    have ht : (d₀.warp b).eq17=b^3*d₀.eq17 := by simp only [eq17,sqU,sqV,warp]; ring
    rw [ht,h.r17 hn,mul_zero]
  intro hn
  obtain ⟨hp,hq⟩ := (h.lower hn).quiet j
  simp [eq19,warp,hp,hq]

end Frame

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
