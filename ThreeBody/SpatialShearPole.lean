module

public import ThreeBody.SpatialShearTorque

/-! # Angular momentum bounds the rate of the outer direction -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shear
open Burrau
open Flyout (innerMass outerMass inner_pos outer_pos)
open Shooting.Inclined (total angular_vector)
open BoundedPair (Tail Trial Outcome turn lengthAt clearance)
open Ejection (jacobi separation radialSpeed)
open Detection (innerRadius rho)
open RadialPhase (Leg lenz reaction response)
open LongRange (Contacts RepeatTest moment_scale moment_add moment_self)
open Average (area_right)
open Beyond (combined ratio outer)
variable {M : Masses} {Q V P Z : Triple3} {X Y : ℝ → E}
  {x y z u w K N : E} {D : Set ℝ} {f : ℝ → Triple3}
  {p q t s r T e v L a b c d j k S A B R σ : ℝ}

variable {g : Leg M f}
namespace Data
variable (h : Data g σ d q a)
include h


omit h in
lemma sight_slope (ht : g.T ≤ t) (hs : size M σ f t ≤ S) :
    ‖directionRate (jacobi M f t) (deriv (jacobi M f) t)‖ ≤
      (1+ratio M)*S/clearance M g.L f t^2 := by
  obtain ⟨hK,hj,_⟩ := size_le.mp hs
  have hk := Beyond.ratio_pos M
  have hS := (norm_nonneg _).trans hj
  have he : ‖outer M f t‖ ≤ (1+ratio M)*S := by
    have hl := norm_sub_le (combined M f t) (ratio M • BoundedPair.turn f t)
    rw [show combined M f t - ratio M • BoundedPair.turn f t = outer M f t from add_sub_cancel_right _ _,
      norm_smul,Real.norm_of_nonneg hk.le] at hl
    rw [add_mul,one_mul]
    exact hl.trans (add_le_add hK (mul_le_mul_of_nonneg_left hj hk.le))
  rw [direction_norm (g.radius ht)]
  exact div_le_div₀ (by positivity) he (pow_pos (g.tail.positive ht) 2)
    (pow_le_pow_left₀ (g.tail.positive ht).le (sub_le_self _ g.tail.pos.le) 2)

lemma lenz_slope (ht : g.T ≤ t) :
    HasDerivAt (lenz M f) (response M f t) t := by
  rcases ht.eq_or_lt with rfl|h'
  · exact RadialPhase.lenz_rate (g.physical le_rfl) h.start
  exact g.vector_deriv h'

lemma error_rate (ht : g.T ≤ t) (hs : size M σ f t ≤ S) :
    ∃ w, HasDerivAt (errorVec M σ f) w t ∧
      ‖w‖ ≤ poleCost M g.L a d*S/clearance M g.L f t^2 := by
  have hd := direction_rate (g.radius ht)
    (Ejection.spectator_diff (g.physical ht) (g.separation_pos ht)).hasDerivAt
  refine ⟨_,(h.lenz_slope ht).add (hd.const_smul σ), (norm_add_le _ _).trans ?_⟩
  rw [norm_smul,Real.norm_eq_abs]
  refine (add_le_add (h.eccentricity ht hs) ((mul_le_of_le_one_left
    (norm_nonneg _) h.sign).trans (sight_slope (g:=g) ht hs))).trans ?_
  have hp := g.tail.positive ht
  have hx := h.pos
  have hS := (nonneg M σ f t).trans hs
  have hl := h.drift
  unfold poleCost
  rw [add_mul (1+ratio M),add_div,add_comm (_ / _ ^ 3)]
  apply add_le_add le_rfl
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right (h.lower ht) hS]

omit h in
lemma fixed (ht : g.T ≤ t) : combined M f t = combined M f g.T :=
  Beyond.same_on_tail (fun _ hu => Beyond.stationary g.law (g.inside hu) (g.separation_pos hu)) ht

end Data

end Tidal.Shear

end ThreeBody.Space
