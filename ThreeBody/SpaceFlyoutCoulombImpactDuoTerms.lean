module

public import ThreeBody.SpaceFlyoutCoulombImpactDuoPower

/-! # Separating the two surviving multipoles to degree nine -/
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

namespace Duo
variable (l : Duo M N e D f d D' f' w τ α)
include l

lemma potential (hn : n≤9)
    (h : Diff τ n (fun t => lengthAt f t^3*C3 M f t)
      (fun t => lengthAt f' t^3*C3 N f' t) a)
    (k : Diff τ n (fun t => lengthAt f t^4*C4 M f t)
      (fun t => lengthAt f' t^4*C4 N f' t) b) :
    Diff τ n (fieldPart M f) (fieldPart N f') (a+b) ∧
      Diff τ n (tidePart M f) (tidePart N f') (3*a+4*b) := by
  have h₅ := l.residual (m:=5) (show n < 2*5 by omega) ⟨_,l.j.fifth⟩ ⟨_,l.k.fifth⟩
  have h₆ := l.residual (m:=6) (show n < 2*6 by omega) l.j.err0 l.k.err0
  have h₇ := l.residual (m:=6) (show n < 2*6 by omega) l.j.err1 l.k.err1
  constructor
  · have hh := (((((l.monopole.zero hn).plus (l.quad.zero hn)).plus h).plus k).plus h₅).plus h₆
    simp only [zero_add,add_zero] at hh
    exact hh.eq (l.j.aligned_arms.mono fun _ ht => ht.base.symm)
      (l.k.aligned_arms.mono fun _ ht => ht.base.symm)
  have hh := (((((l.quad.zero hn).scale 2).plus (h.scale 3)).plus
    (k.scale 4)).plus (h₅.scale 5)).plus h₇
  simp only [mul_zero,zero_add,add_zero] at hh
  apply hh.eq
  · filter_upwards [l.j.aligned_arms] with t ht
    rw [ht.tide]
    ring
  filter_upwards [l.k.aligned_arms] with t ht
  rw [ht.tide]
  ring

lemma power : Diff τ 6 (applied M f) (applied N f')
    (α^3*(skewChange M f τ d-skewChange N f' τ w)) := by
  have he := l.residual (m:=4) (by decide : 6 < 2*4) l.j.err2 l.k.err2
  have hh := ((l.simple_power.plus l.second_force).plus l.third_force).plus he
  simp only [add_zero,zero_add] at hh
  exact hh.eq (l.j.aligned_arms.mono fun _ ht => ht.move.symm)
    (l.k.aligned_arms.mono fun _ ht => ht.move.symm)

end Duo

end Impact

end Tidal.LongRange

end ThreeBody.Space
