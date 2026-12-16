module

public import ThreeBody.SpaceFlyoutCoulombImpactDuoScale

/-! # Common first-order data in normalized Jacobi variables -/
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

lemma Diff.of_rates (hp : HasDerivAt p a τ) (hq : HasDerivAt q a τ) (hi : p τ=q τ) :
    Diff τ 3 p q 0 := by
  have hh := hp.tendsto_slope.sub hq.tendsto_slope
  rw [sub_self] at hh
  apply toDiff1
  apply hh.congr'
  filter_upwards with u
  rw [slope_def_field,slope_def_field,hi,←sub_div,sub_sub_sub_cancel_right]

lemma Site.kinetic_rate (j : Site M e D f τ) :
    HasDerivAt (kineticPart M f) (-(Impact.exterior M (f τ))*dilationAt M f τ /
      inertiaAt M f τ) τ := by
  rw [←j.field_power]
  convert! ((Ejection.spectator_law j.flight j.here j.separate).norm_sq.div_const 2).const_mul
    (outerMass M) using 1
  ring

lemma Sight.weak_tide (j : Sight M e D f τ d) : Lead 3 (chart (tidePart M f) τ) 0 := by
  obtain ⟨x,hx,he⟩ := positive_cube (show 0<9*gm M/2 by have := gm_pos M; positivity)
  have hh := (((j.gap_lead he).power 2).weight
    (j.effect.comp (cube_punctured τ))).factor (c:=innerMass M)
  apply (hh.lower (by decide : 3<2*2)).congr
  filter_upwards [(cube_punctured τ).eventually j.arc.gap] with u hu
  rw [chart,tidePart,Function.comp_apply,mul_div_cancel₀ _ (pow_ne_zero _ hu.ne')]

namespace Duo
variable (l : Duo M N e D f d D' f' w τ α)
include l

lemma first_field : Diff τ 3 (fieldPart M f) (fieldPart N f') 0 := by
  have hl := l.j.exterior_derivative
  rw [l.field,l.dilations,l.sizes] at hl
  have he : exteriorDatum M e f τ=exteriorDatum N e f' τ := by
    rw [exteriorDatum,exteriorDatum,l.field]
  apply Lead.congr (Diff.of_rates hl l.k.exterior_derivative he)
  filter_upwards with u
  rw [exteriorDatum,exteriorDatum,fieldPart,fieldPart,add_sub_add_left_eq_sub]

lemma first_kinetic : Diff τ 3 (kineticPart M f) (kineticPart N f') 0 := by
  have hl := l.j.kinetic_rate
  rw [l.field,l.dilations,l.sizes] at hl
  exact Diff.of_rates hl l.k.kinetic_rate l.kinetic

lemma first_tide : Diff τ 3 (tidePart M f) (tidePart N f') 0 := by
  have hh := l.j.weak_tide.sub l.k.weak_tide
  rw [sub_zero] at hh
  exact hh

lemma first_force : Diff τ 7 (sensor (inertiaAt M f)) (sensor (inertiaAt N f')) 0 :=
  Jet.diff_sensor (n:=7) l.early l.one l.two

lemma first_size : Diff τ 13 (inertiaAt M f) (inertiaAt N f') 0 :=
  ((jet_flat l.one.analytic l.two.analytic).mp l.early).little
    (l.one.analytic.sub l.two.analytic)

lemma first_rate : Diff τ 10 (dilationAt M f) (dilationAt N f') 0 :=
  Jet.impulse_small (n:=9) l.one l.two l.early

lemma inner_start : Diff τ 0 (innerFlow M f) (innerFlow N f') 0 := by
  simpa only [sub_zero] using toDiff0 l.j.inner_limit l.k.inner_limit

lemma first_inner : Diff τ 6 (innerFlow M f) (innerFlow N f') 0 := by
  have hh := (((l.first_force.lower (by decide : 3<7)).plus l.first_field).plus
    l.first_tide).minus (l.first_kinetic.scale 2)
  have hl := hh.integral l.j.core_diff l.k.core_diff l.inner_start
  norm_num at hl
  exact hl

lemma first_outer : Diff τ 6 (outerFlow M f) (outerFlow N f') 0 := by
  have hl := (l.first_rate.lower (by decide : 6<10)).minus l.first_inner
  rw [sub_zero] at hl
  apply hl.eq
  · filter_upwards [l.j.dilation_near] with t ht
    rw [ht,innerFlow,outerFlow,add_sub_cancel_left]
  filter_upwards [l.k.dilation_near] with t ht
  rw [ht,innerFlow,outerFlow,add_sub_cancel_left]

end Duo

end Impact

end Tidal.LongRange

end ThreeBody.Space
