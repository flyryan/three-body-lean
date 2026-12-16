module

public import ThreeBody.SpaceFlyoutCoulombImpactFinalAngle

/-! # All collision directions, including perpendicular and zero odd harmonic -/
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

namespace Twin
variable (l : Twin M e D f d D' f' w τ)
include l
theorem picture :
    Picture M f f' τ τ d w ∨
    (M.m₂=M.m₃ ∧ Picture M f f' τ τ d (-w)) := by
  have hg := l.gram
  have hu : ‖d‖=‖w‖ := l.j.unit.trans l.k.unit.symm
  by_cases hm : M.m₂=M.m₃
  · by_cases hz : ⟪jacobi M f τ,d⟫=0
    · have hw : ⟪jacobi M f' τ,w⟫=0 := by nlinarith [l.angle_sq]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp l.speed_sq with he|he
      · exact .inl ⟨hg.nx,hg.ny,hu,hg.xy,hz.trans hw.symm,he⟩
      exact .inr ⟨hm,hg.nx,hg.ny,by rw [hu,norm_neg],hg.xy,
        by rw [hz,inner_neg_right,hw,neg_zero],by rw [inner_neg_right,he]⟩
    rcases l.same.inclined l.j l.k hz with h|⟨_,h⟩
    · exact .inl h
    exact .inr ⟨hm,h⟩
  exact .inl ⟨hg.nx,hg.ny,hu,hg.xy,l.direction hm,l.normal hm⟩

theorem resolve (H : Complete M e D f) (H' : Complete M e D' f') :
    Resolved M D D' f f' τ τ := by
  rcases l.picture with hp|⟨hm,hp⟩
  · exact .inl (l.j.concurrent l.k H H' hp)
  exact .inr ⟨hm,l.j.swapped l.k H H' hp hm⟩

end Twin

end Impact

end Tidal.LongRange

end ThreeBody.Space
