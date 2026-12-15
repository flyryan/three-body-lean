module

public import ThreeBody.SpaceFlyoutLinkTime

/-! # A common linear lower envelope in regularized time -/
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

def slope (p : ℝ) := max 1 (p/2)
def runway (q s : ℝ) := 480 + (9/20)*q*s

lemma slope_floor (p : ℝ) : 1 ≤ slope p := le_max_left _ _
lemma runway_floor (hq : 1 ≤ q) (hs : 0 ≤ s) : 480 ≤ runway q s :=
  le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg (by norm_num) (zero_le_one.trans hq)) hs)

lemma runway_rate (q s : ℝ) : HasDerivAt (runway q) (9/20*q) s := by
  have hh := ((hasDerivAt_id' s).const_mul (9/20*q)).const_add (480:ℝ)
  rw [mul_one] at hh
  exact hh

lemma Trial.room (g : Trial p k D f) (H : Ray g.leg α)
    (hq : q ≤ slope p) (hs : 0 ≤ s) :
    runway q s + 2 ≤ ⟪axis,jacobi mass f (α s)⟫ := by
  have hv := g.height (H.nonneg hs)
  have hm : 0 ≤ p := zero_le_one.trans g.fast
  have ht := H.nonneg hs
  unfold runway
  rcases le_max_iff.mp hq with h|h
  · linarith only [hv,mul_le_mul_of_nonneg_right h hs,g.later_time H hs,
      mul_le_mul_of_nonneg_right g.fast ht,hs]
  · linarith only [hv,mul_le_mul_of_nonneg_right h hs,
      mul_le_mul_of_nonneg_left (g.forward H hs) hm,mul_nonneg hm hs]

lemma Trial.rate_cap (g : Trial p k D f) (ht : 0 ≤ t) :
    ‖deriv (jacobi mass f) t‖ ≤ 21/10*slope p := by
  have h : p/2 ≤ slope p := le_max_right _ _
  linarith only [g.swift ht,h,g.fast]

end Slow

end Shooting
end Tidal

end ThreeBody.Space
