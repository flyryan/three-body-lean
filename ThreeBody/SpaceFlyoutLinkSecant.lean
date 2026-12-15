module

public import ThreeBody.SpaceFlyoutLinkTarget

/-! # Two-parameter control of the full signed scattering map -/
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

lemma forward_compare (g : Trial p k D f) (h : Trial q l D' f')
    (hq : q ≤ p) (hd : 0 < δ) (hk : |k-l| ≤ δ) (hp : |p-q| ≤ 3*δ) :
    |(target p k-target q l)-(k-l)| ≤ δ/(160*slope q) := by
  obtain ⟨α,ha⟩ := g.exists_ray
  obtain ⟨β,hb⟩ := h.exists_ray
  have H := from_stream (g.stream ha) (h.stream hb) hq hd hk hp
  have h₁ : Tendsto (fun u => ((observe g.leg ∘ α) u).j) atTop (𝓝 (terminal p k)) :=
    g.arrives.comp ha.future
  have h₂ : Tendsto (fun u => ((observe h.leg ∘ β) u).j) atTop (𝓝 (terminal q l)) :=
    h.arrives.comp hb.future
  have hc := H.transfer h₁ h₂
  simp only [Function.comp_apply,ha.start,hb.start,observe] at hc
  have hs := (component _).trans hc
  change |(target p k-target q l) - (signed f 0-signed f' 0)| ≤ _ at hs
  rwa [g.at_launch,h.at_launch] at hs

/-- The two velocities can change together. No positive clearance
between the inner bodies is required in either shot. -/
theorem secant (hp : 1 ≤ p) (hq : 1 ≤ q) (hk : |k| ≤ 1/100) (hl : |l| ≤ 1/100)
    (hu : |k-l| ≤ δ) (hv : |p-q| ≤ 3*δ) :
    |(target p k-target q l)-(k-l)| ≤ δ/(160*slope (min p q)) := by
  rcases ((abs_nonneg _).trans hu).eq_or_lt with hd|hd
  · obtain rfl := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (hu.trans_eq hd.symm) (abs_nonneg _)))
    have he : |p-q| ≤ 0 := by linarith only [hd,hv]
    obtain rfl := sub_eq_zero.mp (abs_nonpos_iff.mp he)
    simp [←hd]
  obtain ⟨_,g⟩ := actual hp hk
  obtain ⟨_,h⟩ := actual hq hl
  rcases le_total q p with hh|hh
  · rw [min_eq_right hh]
    exact forward_compare g h hh hd hu hv
  rw [min_eq_left hh,←abs_neg,neg_sub,show k-l-(target p k-target q l) =
    (target q l-target p k)-(l-k) by ring]
  exact forward_compare h g hh hd ((abs_sub_comm _ _).trans_le hu) ((abs_sub_comm _ _).trans_le hv)

/-- On every slice where the exterior speed changes no faster than
three times the inner velocity, all secants stay within 1/160 of 1. -/
theorem distortion (hp : 1 ≤ p) (hq : 1 ≤ q) (hk : |k| ≤ 1/100) (hl : |l| ≤ 1/100)
    (hv : |p-q| ≤ 3*|k-l|) :
    |(target p k-target q l)-(k-l)| ≤ |k-l|/160 := by
  apply (secant hp hq hk hl le_rfl hv).trans
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num)
    (by linarith only [slope_floor (min p q)])

end Slow

end Shooting
end Tidal

end ThreeBody.Space
