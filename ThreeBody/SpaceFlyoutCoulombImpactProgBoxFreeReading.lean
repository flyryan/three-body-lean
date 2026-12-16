module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxFreePair

/-! # Agreement through degree twenty-five and separation at twenty-six -/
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
namespace ProofBox
open Enclosures
open Engine (num)
local infixl:65 " +ₚ " => Engine.add
local infixl:65 " -ₚ " => Engine.sub
local infixl:70 " *ₚ " => Engine.mul
local infixl:70 " /ₚ " => Engine.byNat
namespace Free

open Lift

variable {side : Bool} {x : Point 12} {R₀ S₀ ℓ₀ : ℝ}

namespace Root
variable (r₀ : Root side x)
include r₀

lemma even_high (ha : 10 ≤ n) (hb : n ≤ 24) (he : n%2=0) :
    halfBatch (firstInput x) 24 n=halfBatch (secondInput x) 24 n := by
  let k : Fin 12 := ⟨n/2-1,by omega⟩
  have hk : k.val=n/2-1 := rfl
  have hs : 10+2*(k.val-4)=n := by omega
  have h := r₀.exact_eq k
  rw [system,ite_eq_right (show k≠0 by omega),ite_eq_right (show k≠1 by omega),
    ite_eq_right (show k≠2 by omega),ite_eq_right (show k≠3 by omega),hs] at h
  exact sub_eq_zero.mp h

theorem match25 (j : Launch (datumA x) M R₀ ℓ τ Q V D f)
    (l : Launch (datumB x) N S₀ ℓ₀ τ Q' V' D' f') :
    Jet 25 (inertiaAt M f) τ (inertiaAt N f') τ := by
  rw [term_jet]
  intro n hn
  by_cases h : n<10
  · rw [j.coefficient (by omega),l.coefficient (by omega),low x h]
  by_cases ho : n%2=1
  · rw [stationary_term rfl rfl j ho,stationary_term rfl rfl l ho]
  have h₂ : n≤24 := by omega
  rw [←read_half _ (inputA x) rfl rfl j h₂,←read_half _ (inputB x) rfl rfl l h₂]
  exact r₀.even_high (by omega) h₂ (by omega)

omit r₀ in
theorem delta26 (j : Launch (datumA x) M R₀ ℓ τ Q V D f)
    (l : Launch (datumB x) N S₀ ℓ₀ τ Q' V' D' f') :
    term (chart (inertiaAt M f) τ) 26-term (chart (inertiaAt N f') τ) 26=terminal x := by
  rw [←read_half _ (inputA x) rfl rfl j (le_refl 26),
    ←read_half _ (inputB x) rfl rfl l (le_refl 26)]
  rfl

theorem split26 (j : Launch (datumA x) M R₀ ℓ τ Q V D f)
    (l : Launch (datumB x) N S₀ ℓ₀ τ Q' V' D' f') :
    ¬Jet 26 (inertiaAt M f) τ (inertiaAt N f') τ := by
  intro k
  have h := (term_jet _ _ _ _ _).mp k 26 le_rfl
  have hp := delta26 j l
  rw [h,sub_self] at hp
  exact r₀.strict_gap hp.symm

end Root

end Free

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
