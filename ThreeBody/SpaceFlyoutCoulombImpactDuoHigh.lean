module

public import ThreeBody.SpaceFlyoutCoulombImpactDuoPlus

/-! # Improved cancellation in the radius, momentum and normalized power -/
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
lemma strong_small : Diff τ 13 (smallAxis M f) (smallAxis N f') 0 := by
  have hh := l.small l.strong_potential.1 l.strong_force
  rw [sub_zero,zero_mul] at hh
  exact hh

lemma strong_large : Diff τ 15 (largeAxis M f) (largeAxis N f') 0 := by
  have hh := (l.strong_size.minus
    ((l.strong_small.power l.fst l.snd 1).scale (coreWeight M)))
  rw [mul_zero,sub_zero] at hh
  have hp := Inertia.marker_pos M
  have hz := mul_pos hp (add_pos l.j.large_pos l.k.large_pos)
  have ht := (l.j.large_limit.add l.k.large_limit).const_mul (Inertia.marker M)
  have he := Lead.divided hh (ht.comp (cube_punctured τ)) hz.ne'
  rw [zero_div] at he
  apply he.congr
  filter_upwards [(cube_punctured τ).eventually (ht.eventually_ne hz.ne')] with u hu
  rw [Function.comp_apply,size_scaled M,size_scaled N,←l.core,←l.outer,
    add_sub_cancel_left,add_sub_cancel_left]
  rw [div_eq_iff hu]
  ring


lemma strong_kinetic : Diff τ 9 (kineticPart M f) (kineticPart N f') 0 := by
  have hi := l.strong_power.integral l.j.kinetic_diff l.k.kinetic_diff
    (l.first_kinetic.lower (by decide : 0<3))
  rw [mul_zero,zero_div] at hi
  exact hi

lemma strong_inner : Diff τ 12 (innerFlow M f) (innerFlow N f') 0 := by
  have hh := (((l.strong_force.plus l.strong_potential.1).plus l.strong_potential.2).minus
    (l.strong_kinetic.scale 2))
  have hi := hh.integral l.j.core_diff l.k.core_diff l.inner_start
  norm_num at hi
  exact hi

lemma strong_outer : Diff τ 12 (outerFlow M f) (outerFlow N f') 0 := by
  have hl := l.strong_rate.minus l.strong_inner
  rw [sub_zero] at hl
  apply hl.eq
  · filter_upwards [l.j.dilation_near] with t ht
    rw [ht,innerFlow,outerFlow,add_sub_cancel_left]
  filter_upwards [l.k.dilation_near] with t ht
  rw [ht,innerFlow,outerFlow,add_sub_cancel_left]

lemma next_monopole : Diff τ 10 (C0 M f) (C0 N f') 0 := by
  have hr := l.k.large_limit
  rw [←l.initial_large] at hr
  have hh := (l.strong_large.lower (by decide : 10<15)).reciprocal
    l.j.large_limit hr l.j.large_pos.ne' l.j.large_pos.ne'
  unfold C0
  simpa only [largeAxis,one_div,inv_div,neg_zero,zero_div] using hh

end DuoPlus

end Impact

end Tidal.LongRange

end ThreeBody.Space
