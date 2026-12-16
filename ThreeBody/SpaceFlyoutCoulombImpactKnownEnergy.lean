module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownValid
public import ThreeBody.SpaceFlyoutCoulombImpactKnownExclusion

/-! # Identifying an unmeasured energy at fixed physical parameters -/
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

variable {i j : Data}

namespace Reflected

lemma ratio (z₀ : Reflected i j)
    (h₁₂ : i.c12=j.c12) (h₁₄ : i.c14=j.c14) (h₁₆ : i.c16=j.c16) :
    i.g/i.h < 12/11 := by
  have hw := z₀.valid
  exact hw.outsider (Frame.vanishes12 hw (by rw [z₀.read_positive,z₀.read_negative,h₁₂]))
    (Frame.vanishes14 hw (by rw [z₀.read_positive,z₀.read_negative,h₁₄]))
    (Frame.vanishes16 hw (by rw [z₀.read_positive,z₀.read_negative,h₁₆]))

lemma excluded (z₀ : Reflected i j)
    (h₁₂ : i.c12=j.c12) (h₁₄ : i.c14=j.c14) (h₁₅ : i.c15=j.c15)
    (h₁₆ : i.c16=j.c16) (h₁₇ : i.c17=j.c17) (h₁₈ : i.c18=j.c18)
    (h₂₀ : i.c20=j.c20) : False := by
  apply Frame.impossible z₀.valid <;> rw [z₀.read_positive,z₀.read_negative] <;> assumption

end Reflected

lemma Match.limit (z₀ : Match i j)
    (h₁₂ : i.c12=j.c12) (h₁₄ : i.c14=j.c14) (h₁₆ : i.c16=j.c16) :
    Lift.energy i=Lift.energy j ∨ i.g/i.h<12/11 := by
  rcases z₀.either with h|h|h
  · exact Or.inl h
  · exact Or.inr (h.ratio h₁₂ h₁₄ h₁₆)
  right
  rw [z₀.all,z₀.single]
  exact h.ratio h₁₂.symm h₁₄.symm h₁₆.symm

lemma Match.identify (z₀ : Match i j)
    (h₁₂ : i.c12=j.c12) (h₁₄ : i.c14=j.c14) (h₁₅ : i.c15=j.c15)
    (h₁₆ : i.c16=j.c16) (h₁₇ : i.c17=j.c17) (h₁₈ : i.c18=j.c18)
    (h₂₀ : i.c20=j.c20) : Lift.energy i=Lift.energy j := by
  rcases z₀.either with h|h|h
  · exact h
  · exact (h.excluded h₁₂ h₁₄ h₁₅ h₁₆ h₁₇ h₁₈ h₂₀).elim
  exact (h.excluded h₁₂.symm h₁₄.symm h₁₅.symm h₁₆.symm h₁₇.symm h₁₈.symm h₂₀.symm).elim

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
