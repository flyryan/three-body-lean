module

public import ThreeBody.SpaceFlyoutLinkPersist

/-! # An integrable secant error and its two-time consequence -/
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

namespace Compare
variable (H : Compare q δ z₃ z₄)
include H

lemma rotation_difference (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖((z₃ t).j - (z₄ t).j) - ((z₃ s).j - (z₄ s).j)‖ ≤
      3*(δ/q)/runway q s - 3*(δ/q)/runway q t := by
  apply Burrau.displacement (m:=fun u => (z₃ u).j - (z₄ u).j)
    (g₀:=fun u => 3*(δ/q)/runway q u) hst
  intro u hu
  have hn := hs.trans hu.1
  refine ⟨_,_,(H.first_law u hn).rotation.sub (H.second_law u hn).rotation,
    budget_rate H.speed hn (δ/q),?_⟩
  apply (H.persists hn).spin_rate.trans
  rw [neg_neg,mul_assoc,mul_div_cancel₀ δ (zero_lt_one.trans_le H.speed).ne']
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith only [H.pos]

theorem residual (hs : 0 ≤ s)
    (ha : Tendsto (fun u => (z₃ u).j) atTop (𝓝 x))
    (hb : Tendsto (fun u => (z₄ u).j) atTop (𝓝 y)) :
    ‖(x-y) - ((z₃ s).j - (z₄ s).j)‖ ≤ 3*(δ/q)/runway q s := by
  apply le_of_tendsto ((ha.sub hb).sub_const ((z₃ s).j - (z₄ s).j)).norm
  filter_upwards [eventually_ge_atTop s] with t ht
  refine (H.rotation_difference hs ht).trans (sub_le_self _ ?_)
  have := H.positive (hs.trans ht)
  have := H.pos
  have := zero_lt_one.trans_le H.speed
  positivity

theorem transfer (ha : Tendsto (fun u => (z₃ u).j) atTop (𝓝 x))
    (hb : Tendsto (fun u => (z₄ u).j) atTop (𝓝 y)) :
    ‖(x-y) - ((z₃ 0).j - (z₄ 0).j)‖ ≤ δ/(160*q) := by
  apply (H.residual le_rfl ha hb).trans_eq
  have hq := zero_lt_one.trans_le H.speed
  rw [runway,mul_zero,add_zero]
  field_simp
  ring

end Compare

end Slow

end Shooting
end Tidal

end ThreeBody.Space
