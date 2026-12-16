module

public import ThreeBody.SpaceFlyoutCoulombImpactDuoRate

/-! # The degree-sixteen balance for arbitrary masses -/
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

lemma speed_odd : Diff τ 7 (fun t => lengthAt f t^3*P3 M f t)
    (fun t => lengthAt f' t^3*P3 N f' t) 0 := by
  obtain ⟨_,hj⟩ := l.j.odd_force.2
  obtain ⟨_,hk⟩ := l.k.odd_force.2
  have hl := (hj.const_mul (binding M^3)).sub (hk.const_mul (binding N^3))
  have he : ∃ a, Diff τ 3 (fun t => binding M^3*P3 M f t)
      (fun t => binding N^3*P3 N f' t) a := by
    refine ⟨_,toDiff1 (hl.congr' ?_)⟩
    filter_upwards with t
    rw [←mul_div_assoc,←mul_div_assoc,mul_sub,mul_sub,l.j.weighted_cubic,l.k.weighted_cubic,
      l.core,l.octupoles,l.ratio,l.skew_eq,←sub_div,sub_sub_sub_cancel_right]
  obtain ⟨_,h⟩ := he
  have ht := l.restore (m:=2) (p:=P3 M f) (q:=P3 N f') (h.lower (by decide : 1<3))
    ⟨_,l.k.odd_force.1⟩ (by decide)
  rw [mul_zero] at ht
  exact ht

lemma motion_term : Diff τ 7 (applied M f) (applied N f')
    (α^2*(shapePower M (jacobi M f τ) (deriv (jacobi M f) τ) d -
      shapePower N (jacobi N f' τ) (deriv (jacobi N f') τ) w)) := by
  have he := l.residual (m:=4) (by decide : 7<2*4) l.j.err2 l.k.err2
  have hh := ((l.next_power.plus l.speed_term).plus l.speed_odd).plus he
  simp only [add_zero,zero_add] at hh
  exact hh.eq (l.j.aligned_arms.mono fun _ ht => ht.move.symm)
    (l.k.aligned_arms.mono fun _ ht => ht.move.symm)

lemma force_sixteen : Diff τ 10 (sensor (inertiaAt M f)) (sensor (inertiaAt N f'))
    (α^2/105*(degree16 M (jacobi M f τ) (deriv (jacobi M f) τ) d -
      degree16 N (jacobi N f' τ) (deriv (jacobi N f') τ) w)) := by
  obtain ⟨a,ha⟩ := Jet.sensor_next (n:=10) l.through l.one l.two
  have hh := l.balance (m:=7) ha l.position_terms.1 l.position_terms.2 l.motion_term
  norm_num at hh
  rw [show α^5=α^2*α^3 by ring,l.root] at hh
  convert! ha using 1
  rw [degree16,degree16,←l.residue]
  simp only [shapeBending,div_eq_mul_inv] at hh ⊢
  linarith only [hh]

end DuoPlus

end Impact

end Tidal.LongRange

end ThreeBody.Space
