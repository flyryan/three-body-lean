module

public import ThreeBody.SpaceFlyoutCoulombImpactProgPhysical

/-! # Vanishing of convolutions at odd indices for stationary data -/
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
def empty : Layer ℝ := ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩

/-- Odd coefficients preceding level n vanish. -/
def Flat (l : Table ℝ) (n : ℕ) := ∀ i<n, i%2=1 → l i=empty

namespace Flat
variable {l : Table ℝ} (q₀ : Flat l n) (ho : n%2=1)
include q₀ ho

lemma delayed (f₀ : Layer ℝ → ℝ) (hf : f₀ empty=0) {k : ℕ} (hk : 0 < k)
    (he : k%2=0) : lag l n k f₀=0 := by
  rw [lag_real,offset]
  split
  · rw [q₀ _ (by omega) (by omega),hf]
  rfl

lemma convolution_zero (f₀ g₀ : Layer ℝ → ℝ) (hf : f₀ empty=0) (hg : g₀ empty=0) :
    middle l n f₀ g₀=0 := by
  rw [middle_real,mid]
  apply Finset.sum_eq_zero
  intro i hi
  have hh := Finset.mem_range.mp hi
  by_cases h : (i+1)%2=1
  · rw [q₀ _ (by omega) h,hf,zero_mul]
  rw [q₀ (n-(i+1)) (by omega) (by omega),hg,mul_zero]

lemma adjust_zero (f₀ g₀ : Layer ℝ → ℝ) (hf : f₀ empty=0) (hg : g₀ empty=0) :
    adjust l n f₀ g₀=0 := by
  rw [adjust_real,correction]
  apply Finset.sum_eq_zero
  intro i hi
  have hh := Finset.mem_range.mp hi
  by_cases h : (i+1)%2=1
  · rw [q₀ _ (by omega) h,hf,mul_zero,zero_mul]
  rw [q₀ (n-(i+1)) (by omega) (by omega),hg,mul_zero]

end Flat

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
