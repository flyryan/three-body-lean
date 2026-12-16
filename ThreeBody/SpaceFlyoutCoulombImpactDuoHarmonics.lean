module

public import ThreeBody.SpaceFlyoutCoulombImpactDuoAcceleration

/-! # The first surviving fifth moment and the lower terms in the same observation -/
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

namespace DuoPlus
variable (l : DuoPlus M N e D f d D' f' w τ α)
include l

lemma third_term : Diff τ 10 (fun t => lengthAt f t^3*C3 M f t)
    (fun t => lengthAt f' t^3*C3 N f' t) 0 := by
  obtain ⟨_,hj⟩ := Multipole.third l.j.line l.j.range2
  obtain ⟨_,hk⟩ := Multipole.third l.k.line l.k.range2
  have h := hj.scale (pedestal M f τ 3 7 (A3 M))
  have h' := hk.scale (pedestal N f' τ 3 7 (A3 N))
  rw [static_cubic _ _ _ _ l.j.radius_pos,moving_cubic,l.core,l.octupoles,
    ←static_cubic _ _ _ _ l.k.radius_pos,l.skew_eq] at h
  rw [moving_cubic] at h'
  have he := l.combine (n:=4) (i:=2) (k:=6) (a:=A3 M) (b:=A3 N)
    ((toDiff (h.diff h')).lower (by decide : 4<3*2)) hj.value hk.value (by decide)
  rw [mul_zero] at he
  exact he

lemma fourth_term : Diff τ 10 (fun t => lengthAt f t^4*C4 M f t)
    (fun t => lengthAt f' t^4*C4 N f' t) 0 := by
  obtain ⟨_,_,hj⟩ := Multipole.fourth l.j.line l.j.range2
  obtain ⟨_,_,hk⟩ := Multipole.fourth l.k.line l.k.range2
  have h := hj.scale (pedestal M f τ 4 9 (A4 M))
  have h' := hk.scale (pedestal N f' τ 4 9 (A4 N))
  rw [static_quartic,l.quartic_eq,←static_quartic] at h
  have he := l.combine (n:=2) (i:=3) (k:=8) (a:=A4 M) (b:=A4 N)
    ((h.linear h').lower (by decide : 2<3)) hj.value hk.value (by decide)
  rw [mul_zero] at he
  exact he

lemma fifth_term : Diff τ 10 (fun t => lengthAt f t^5*C5 M f t)
    (fun t => lengthAt f' t^5*C5 N f' t)
    (α^5*(quintic M (jacobi M f τ) d-quintic N (jacobi N f' τ) w)) := by
  have hh := toDiff0 (l.j.fifth.const_mul (binding M^5))
    (l.k.fifth.const_mul (binding N^5))
  exact l.restore (n:=0) (m:=4) (p:=C5 M f) (q:=C5 N f') hh ⟨_,l.k.fifth⟩ (by decide)

lemma position_terms :
    let U := α^2*(shapeBending M (jacobi M f τ) (deriv (jacobi M f) τ) d -
      shapeBending N (jacobi N f' τ) (deriv (jacobi N f') τ) w)
    let V := α^5*(quintic M (jacobi M f τ) d - quintic N (jacobi N f' τ) w)
    Diff τ 10 (fieldPart M f) (fieldPart N f') (U+V) ∧
      Diff τ 10 (tidePart M f) (tidePart N f') (2*U+5*V) := by
  have h₆ := l.residual (m:=6) (by decide : 10<2*6) l.j.err0 l.k.err0
  have h₇ := l.residual (m:=6) (by decide : 10<2*6) l.j.err1 l.k.err1
  constructor
  · have hh := ((((l.next_monopole.plus l.second_term).plus
      l.third_term).plus l.fourth_term).plus l.fifth_term).plus h₆
    simp only [zero_add,add_zero] at hh
    exact hh.eq (l.j.aligned_arms.mono fun _ ht => ht.base.symm)
      (l.k.aligned_arms.mono fun _ ht => ht.base.symm)
  have hh := ((((l.second_term.scale 2).plus (l.third_term.scale 3)).plus
    (l.fourth_term.scale 4)).plus (l.fifth_term.scale 5)).plus h₇
  simp only [mul_zero,add_zero] at hh
  apply hh.eq
  · filter_upwards [l.j.aligned_arms] with t ht
    rw [ht.tide]
    ring
  filter_upwards [l.k.aligned_arms] with t ht
  rw [ht.tide]
  ring

end DuoPlus

end Impact

end Tidal.LongRange

end ThreeBody.Space
