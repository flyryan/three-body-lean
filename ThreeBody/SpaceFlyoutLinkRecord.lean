module

public import ThreeBody.SpaceFlyoutLinkPoint

/-! # Every physical shot provides an admissible stream -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Shooting
open BoundedPair (Tail Outcome lengthAt clearance Opening angularCost)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open RadialPhase (Leg Frequency Clock lenz vector reaction response pairing)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
variable {z : ℝ → Phase} {α : ℝ → ℝ} {Zf : ℝ → ℝ → Phase} {Vf : ℝ → Triple3}
namespace Slow

open RadialPhase (instant outside)
open Tilt (mass base normal axis initial)
variable {p q : ℝ} {f' : ℝ → Triple3} {D' : Set ℝ} {α' : ℝ → ℝ}

namespace Trial
variable (g : Trial p k D f)
include g

lemma initial_value : observe g.leg 0 = release p k := by
  have ho : Sundman.ordinary (f 0) := by rw [g.run.position];exact Tilt.ordinary
  have he := RadialPhase.instant_eq (g.leg.physical (t:=0) le_rfl) ho
  have hx : ⟪base, normal⟫ = 0 := by simp [dot3,Tilt.base,Tilt.normal]
  rw [observe,impulse,lengthAt,innerRadius,he,RadialPhase.lenz_regular mass ho,
    specific,vector,BoundedPair.turn,spin,g.start_speed,jacobi,g.run.position,g.run.velocity.deriv,
    Tilt.velocity_pair,Tilt.initial_pair,Tilt.initial_offset,Tilt.base_norm,real_inner_smul_right,
    hx,two,norm_smul,Tilt.normal_norm,Real.norm_eq_abs]
  norm_num [release]

variable (H : Ray g.leg α)
include H

lemma enclosure (hs : 0 ≤ s) (h₁ : 1 ≤ q) (h₂ : q ≤ slope p) :
    Band (runway q s) (observe g.leg (α s)) := by
  have hn := H.nonneg hs
  have hl := runway_floor h₁ hs
  have hp : 0 < runway q s := lt_of_lt_of_le (by norm_num) hl
  have hd := g.room H h₂ hs
  have hu : runway q s ≤ separation (f (α s)) :=
    remote Tilt.axis_norm (g.tail.short _ hn).le hd
  refine ⟨hl,hd,g.energy hn,g.short hn,g.moderate hn,?_,?_⟩
  · rw [observed_F]
    have hh := RadialPhase.field_estimate mass hp hu
    rw [show mass.G*mass.m₁ = 1 by norm_num [Tilt.mass]] at hh
    apply hh.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [show ‖pair (f (α s))‖ ≤ 11/10 from g.short hn]
  · rw [observed_G,←Tilt.gravity]
    exact BoundedPair.pull_bound hp hu

lemma system (hs : 0 ≤ s) : System (observe g.leg ∘ α) s := by
  constructor
  · rw [Function.comp_apply,observed_O,Point.dw,observed_F]
    exact H.velocity hs
  · rw [Function.comp_apply,Point.dO,observed_F]
    have hd := H.oscillator hs
    unfold core at hd
    rw [two] at hd
    exact hd
  · rw [Function.comp_apply,Point.dh,observed_F]
    exact H.inner_energy hs
  · rw [Function.comp_apply,Point.da,observed_F,←two]
    exact H.eccentricity hs
  · rw [Function.comp_apply,Point.dj,observed_F]
    exact H.rotation hs
  · exact H.exterior hs
  · rw [Function.comp_apply,Point.dv,observed_G]
    exact H.retreat hs

theorem stream : Stream p k (observe g.leg ∘ α) where
  large := g.fast
  small := g.small
  start := by rw [Function.comp_apply,H.start,g.initial_value]
  box := fun _ ht _ hq h => g.enclosure H ht hq h
  slow := fun _ ht => g.rate_cap (H.nonneg ht)
  motion := fun _ ht => g.system H ht

end Trial

end Slow

end Shooting
end Tidal

end ThreeBody.Space
