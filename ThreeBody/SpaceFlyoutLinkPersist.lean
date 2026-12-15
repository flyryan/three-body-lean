module

public import ThreeBody.SpaceFlyoutLinkMargins

/-! # The comparison survives every finite interval -/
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

lemma improves (ht : 0 ≤ t)
    (h : ∀ s ∈ Icc (0:ℝ) t, Near (runway q s) δ (z₃ s) (z₄ s)) :
    0 < boxes (runway q t) δ (z₃ t) (z₄ t) := by
  have h₀ := H.starts
  simp only [boxes,lt_min_iff] at h₀ ⊢
  refine ⟨⟨h₀.1.1.trans_le ?_,h₀.1.2.trans_le ?_⟩,h₀.2.1.trans_le ?_,h₀.2.2.trans_le ?_⟩
  · apply increase (p₀:=fun s => (27/10*scale (runway q s) δ)^2 -
      metric (z₃ s) (z₄ s)) ht
    intro s hs
    refine ⟨_,(harmonic_budget q δ s).sub
      (derivative (H.first_law s hs.1) (H.second_law s hs.1)),sub_nonneg.mpr ?_⟩
    apply (h _ hs).flux_le.trans
    rw [mul_assoc (6561/25000*q)]
    linarith only [mul_le_mul_of_nonneg_right H.speed (mul_pos (h _ hs).amplitude H.pos).le,
      mul_pos (h _ hs).amplitude H.pos]
  · apply safe (m:=fun s => (z₃ s).h-(z₄ s).h) (u:=fun s => reserve (runway q s) δ) ht
    intro s hs
    refine ⟨_,_,(H.first_law s hs.1).energy.sub (H.second_law s hs.1).energy,
      heat_budget H.speed hs.1 δ,?_⟩
    apply (h s hs).heat_rate.trans
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_right _ H.pos.le
    linarith only [H.speed]
  · apply safe (m:=fun s => (z₃ s).v-(z₄ s).v)
      (u:=fun s => 1/5*scale (runway q s) δ) ht
    intro s hs
    refine ⟨_,_,(H.first_law s hs.1).velocity.sub (H.second_law s hs.1).velocity,
      motion_budget q δ s,?_⟩
    exact (h s hs).outer_heat.trans (by
      linarith only [H.pos,mul_le_mul_of_nonneg_right H.speed H.pos.le])
  · apply safe (m:=fun s => (z₃ s).y-(z₄ s).y)
      (u:=fun s => 13/5*runway q s*scale (runway q s) δ) ht
    intro s hs
    refine ⟨_,_,(H.first_law s hs.1).outside.sub (H.second_law s hs.1).outside,
      position_budget q δ s,?_⟩
    apply ((h s hs).drift_y H.speed (H.slower s hs.1)).trans
    exact mul_le_mul_of_nonneg_right (by linarith only [H.speed]) (h s hs).amplitude.le

theorem persists (ht : 0 ≤ t) : Near (runway q t) δ (z₃ t) (z₄ t) := by
  have hh := Bounds.Arc.strict_prefix
    (q:=fun s => boxes (runway q s) δ (z₃ s) (z₄ s)) ht H.starts.le
    (fun _ hs => H.continuous hs.1)
    (fun _ hs h => H.improves hs.1 (fun u hu => H.inside hu.1 (h u hu)))
  exact H.inside ht hh.le

end Compare

end Slow

end Shooting
end Tidal

end ThreeBody.Space
