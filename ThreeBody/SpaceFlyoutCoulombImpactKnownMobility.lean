module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownProjected

/-! # The velocity determinant and the last affine equation. -/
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

namespace Locator
open Narrow

namespace Ledger
variable {k : ℝ} {d₀ : Frame}
variable (l : Ledger d₀ k r t) (j₀ : Room k r t) (hk : 0<k)
include l j₀ hk

lemma at_move (b : ℝ) :
    Location (d₀.move b) (quotient k r t) t (k*t) := by
  have h := l.locate j₀ hk
  exact ⟨h.skew,h.mix,h.square,h.pos,h.sum⟩

lemma fixed16 (b : ℝ) : (d₀.move b).eq16=0 := by
  have h : (d₀.move b).normal=d₀ := by
    simp only [Frame.move,Frame.normal,Frame.increment,Frame.tau,sub_add_cancel]
    congr 1
    · exact l.quiet.1.symm
    exact l.quiet.2.symm
  rw [←Frame.normal_sixteen,h]
  exact (l.levels j₀.time j₀.early hk).r16

theorem at18 (b : ℝ) :
    (d₀.move b).eq18=0 ↔ residual k r t+d₀.tau*b^2*turnCoeff k r t=0 := by
  rw [(l.at_move j₀ hk b).eliminate18 (l.fixed16 j₀ hk b)]
  change P8 d₀.sqU _ _ _+d₀.tau*form _ _ _ b (d₀.tilt*b)=0 ↔ _
  rw [l.tilt j₀ hk]
  unfold turnCoeff residual form
  simp only [show (d₀.move b).sqU=d₀.sqU from rfl,←l.center]
  constructor <;> intro h <;> linear_combination h

lemma aligned_rows (j : d₀.Valid) (hh : minor k r t=0) (b : ℝ) :
    (d₀.move b).Levels 17 := by
  have jl := l.levels j₀.time j₀.early hk
  have hp := (Frame.lateral_pos j jl).ne'
  refine ⟨jl.r12,jl.r14,?_,l.fixed16 j₀ hk b,fun _ => ?_,by omega,by omega⟩
  · have loc := l.locate j₀ hk
    apply (l.at_move j₀ hk b).fifteen
    have he : P7 d₀.sqU (quotient k r t) t (k*t)≠0 :=
      right_ne_zero_of_mul (loc.lateral ▸ hp)
    rw [show (d₀.move b).sqU=d₀.sqU from rfl]
    simp only [Frame.move,l.tilt j₀ hk,slopeCoeff,←l.center]
    unfold minor at hh
    simp only [←l.center] at hh
    field_simp
    linear_combination b*hh
  rw [Frame.line]
  change d₀.axial*b+d₀.lateral*(d₀.tilt*b)=0
  rw [Frame.tilt]
  field_simp
  ring

end Ledger
end Locator

end Resolution
end ContactSeries
end Impact

end Tidal.LongRange

end ThreeBody.Space
