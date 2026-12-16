module

public import ThreeBody.SpaceFlyoutCoulombImpactProgReconstruct

/-! # All-order coefficient calculation for Newtonian binary contacts -/
@[expose] public section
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
namespace Program
variable {N₀ : ℕ} {R : ℝ} {i : Data}

theorem center (j : Frame M e D f τ d ℓ R X Y) (hn : n≤N₀) :
    batch (input (snapshot M ℓ (instant M e f τ) (jacobi M f τ)
      (deriv (jacobi M f) τ) d)) N₀ n=term (chart (inertiaAt M f) τ) n := by
  rw [snapshot_eq _ _ _ _ _ j.positive j.radius_pos,←j.radius,j.expansion]
  exact value_eq j.reduced _ _ hn

/-- No cutoff in the order. An exact coefficient query coincides with
the measured inertia term in the signed real cube-root clock. -/
theorem physical (j : Sight M e D f τ d) (hl : ℓ^3=9*gm M/2)
    (H : MaximalFlight M Q V D f) (ho : Sundman.ordinary Q)
    (hi : snapshot M ℓ (instant M e f τ) (jacobi M f τ) (deriv (jacobi M f) τ) d=i)
    (hn : n≤N₀) :
    batch (input i) N₀ n=term (chart (inertiaAt M f) τ) n := by
  obtain ⟨_,_,l₀⟩ := normalized j hl H ho
  rw [←hi]
  exact center l₀ hn

theorem ledger (j : Sight M e D f τ d) (hl : ℓ^3=9*gm M/2)
    (H : MaximalFlight M Q V D f) (ho : Sundman.ordinary Q)
    (hi : snapshot M ℓ (instant M e f τ) (jacobi M f τ) (deriv (jacobi M f) τ) d=i)
    (hn : n≤20) :
    coefficient (input i) n=i.coefficient n := by
  rw [coefficient,physical j hl H ho hi le_rfl,observed j hl H ho hn,hi]

/-- Executable scalar names for the rational part of the model. -/
noncomputable def decode (v : Input ℚ) : Data :=
  ⟨v.I,v.Λ,v.z,v.p,v.y,v.V,v.a,v.g,v.h,v.w,v.r⟩

lemma reads_rat (v : Input ℚ) :
    Reads (fun (x : ℚ) (y : ℝ) => (x:ℝ)=y) v (input (decode v)) := by
  constructor <;> rfl

/-- On physical rational inputs this interprets a computation over
rationals as an exact statement about a Newtonian contact. -/
theorem rational {u₀ : Input ℚ} (j : Sight M e D f τ d) (hl : ℓ^3=9*gm M/2)
    (H : MaximalFlight M Q V D f) (ho : Sundman.ordinary Q)
    (hi : snapshot M ℓ (instant M e f τ) (jacobi M f τ)
      (deriv (jacobi M f) τ) d=decode u₀)
    (hn : n≤N₀) :
    ((batch u₀ N₀ n : ℚ) : ℝ)=term (chart (inertiaAt M f) τ) n :=
  (rat_ok.agree_batch (reads_rat u₀) hn).trans (physical j hl H ho hi hn)

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
