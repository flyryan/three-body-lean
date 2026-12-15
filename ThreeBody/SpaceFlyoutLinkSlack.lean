module

public import ThreeBody.SpaceFlyoutLinkGrowth

/-! # Four comparison margins and their continuity -/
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

variable {z₁ z₂ : Point} {z₃ z₄ : ℝ → Point} {δ X : ℝ}

def boxes (b δ : ℝ) (u v : Point) :=
  min (min ((27/10*scale b δ)^2 - metric u v) (reserve b δ - |u.h-v.h|))
    (min (1/5*scale b δ - ‖u.v-v.v‖) (13/5*b*scale b δ - ‖u.y-v.y‖))

lemma boxes_nonneg : 0 ≤ boxes b δ z₁ z₂ ↔ Close b δ z₁ z₂ := by
  simp only [boxes,le_min_iff,sub_nonneg]
  exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨a,b,c,d⟩,fun H =>
    ⟨⟨H.harmonic,H.heat⟩,H.velocity,H.displacement⟩⟩

structure Compare (q δ : ℝ) (z₃ z₄ : ℝ → Point) : Prop where
  speed : 1 ≤ q
  pos : 0 < δ
  initial : 0 < boxes 480 δ (z₃ 0) (z₄ 0)
  first : ∀ t ≥ 0, Band (runway q t) (z₃ t)
  second : ∀ t ≥ 0, Band (runway q t) (z₄ t)
  first_law : ∀ t ≥ 0, System z₃ t
  second_law : ∀ t ≥ 0, System z₄ t
  slower : ∀ t ≥ 0, ‖(z₄ t).v‖ ≤ 21/10*q

namespace Compare
variable (H : Compare q δ z₃ z₄)
include H

lemma inside (ht : 0 ≤ t) (hs : 0 ≤ boxes (runway q t) δ (z₃ t) (z₄ t)) :
    Near (runway q t) δ (z₃ t) (z₄ t) :=
  ⟨boxes_nonneg.mp hs,H.pos,H.first t ht,H.second t ht⟩

lemma positive (ht : 0 ≤ t) : 0 < runway q t :=
  lt_of_lt_of_le (by norm_num) (runway_floor H.speed ht)

lemma starts : 0 < boxes (runway q 0) δ (z₃ 0) (z₄ 0) := by
  simpa only [runway,mul_zero,add_zero] using H.initial

lemma continuous (ht : 0 ≤ t) :
    ContinuousAt (fun s => boxes (runway q s) δ (z₃ s) (z₄ s)) t := by
  have hc := (runway_rate q t).continuousAt
  have hf := H.first_law t ht
  have hs := H.second_law t ht
  have ha := (derivative hf hs).continuousAt
  have hh := (hf.energy.sub hs.energy).continuousAt.abs
  have hv := (hf.velocity.sub hs.velocity).continuousAt.norm
  have hy := (hf.outside.sub hs.outside).continuousAt.norm
  have h₀ : ContinuousAt (fun s => scale (runway q s) δ) t :=
    (hc.div_const _).mul continuousAt_const
  have h₁ : ContinuousAt (fun s => reserve (runway q s) δ) t :=
    continuousAt_const.sub (continuousAt_const.div hc (H.positive ht).ne')
  have h₂ : ContinuousAt (fun s => (27/10*scale (runway q s) δ)^2) t :=
    ((continuousAt_const (y:=(27/10:ℝ))).mul h₀).pow 2
  have h₃ : ContinuousAt (fun s => 1/5*scale (runway q s) δ) t :=
    (continuousAt_const (y:=(1/5:ℝ))).mul h₀
  have h₄ : ContinuousAt (fun s => 13/5*runway q s*scale (runway q s) δ) t :=
    ((continuousAt_const (y:=(13/5:ℝ))).mul hc).mul h₀
  exact ((h₂.sub ha).inf (h₁.sub hh)).inf ((h₃.sub hv).inf (h₄.sub hy))

end Compare

end Slow

end Shooting
end Tidal

end ThreeBody.Space
