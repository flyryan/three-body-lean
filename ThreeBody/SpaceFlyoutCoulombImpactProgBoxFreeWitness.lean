module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxFreeObservation
public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxFreeRanges

/-! # Lifting both roots to all-time motions and simultaneous observations -/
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
open Shooting.Inclined (total)
variable {side : Bool} {x : Point 12} {R₀ S₀ ℓ₀ : ℝ}

/-- Agreement at the same date with an unknown total energy. The first
input has smaller energy and larger absolute angular momentum. Both
angular momenta are nonzero. -/
structure Witness (side : Bool) (M N : Masses) (Q V Q' V' : Triple3)
    (f f' : ℝ → Triple3) (t : ℝ) : Prop where
  one : Realization M Q V f t
  two : Realization N Q' V' f' t
  negative : M.energyOf Q V < 0
  ordered : M.energyOf Q V < N.energyOf Q' V'
  energy : if side then 0 < N.energyOf Q' V' else N.energyOf Q' V' < 0
  momentum : 0 < ‖total N Q' V'‖^2 ∧ ‖total N Q' V'‖^2 < ‖total M Q V‖^2
  observations : Difference side (inertiaAt M f) (inertiaAt N f') t

theorem Root.witness (r₀ : Root side x)
    (j : Launch (datumA x) M R₀ ℓ t Q V D f)
    (l : Launch (datumB x) N S₀ ℓ₀ t Q' V' D' f') :
    Witness side M N Q V Q' V' f f' t := by
  have hd := j.global r₀.fastA
  have hd' := l.global r₀.fastB
  subst D D'
  have he := Root.energies j l
  refine ⟨realization j rfl rfl,realization l rfl rfl,?_,?_,?_,
    r₀.spin_order j l,r₀.difference j l⟩
  · rw [he.1]
    exact r₀.signs.energy
  · rw [he.1,he.2]
    exact r₀.signs.totals
  rw [he.2]
  exact r₀.signs.split

theorem Root.provide (r₀ : Root side x) {G : ℝ} (hG : 0<G) :
    ∃ M N : Masses, M.G=G ∧ N.G=G ∧ Ranges side M N ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ Q V Q' V' f f', Witness side M N Q V Q' V' f f' t := by
  obtain ⟨M,_,_,hM,u₀,h₁⟩ := r₀.possibleA.provide hG
  obtain ⟨N,_,_,hN,v₀,h₂⟩ := r₀.possibleB.provide hG
  refine ⟨M,N,hM,hN,r₀.ranges u₀ v₀,?_⟩
  filter_upwards [h₁,h₂] with t ht ht'
  obtain ⟨_,_,_,_,j⟩ := ht
  obtain ⟨_,_,_,_,l⟩ := ht'
  exact ⟨_,_,_,_,_,_,r₀.witness j l⟩

end Free

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
