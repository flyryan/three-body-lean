module

public import ThreeBody.SpatialShearData

/-! # The spin and eccentricity rates shrink with the initial misalignment -/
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


lemma torque (ht : g.T ≤ t) (hs : size M σ f t ≤ S) :
    ‖moment (pair (f t)) (Bounds.field M (f t))‖ ≤
      (torqueCost M g.L a*S/clearance M g.L f t^3)*lengthAt f t := by
  obtain ⟨_,hj,hw⟩ := size_le.mp hs
  have hm := cross_size (g.separation_pos ht) (g.radius ht)
    (g.tail.short _ ht).le (h.speeds ht).2 hj hw
  have hy : ‖Flyout.offset M (f t)‖ ≤ 2*clearance M g.L f t := by
    have hi := h.wide.trans (h.lower ht)
    change rho M f t ≤ _
    unfold clearance at *
    linarith only [hi]
  refine (torque_size M (g.tail.positive ht) (g.tail.clear ht) (g.radius ht) hy hm).trans_eq ?_
  unfold torqueCost lengthAt innerRadius
  ring

lemma spin_rate (ht : g.T ≤ t) (hs : size M σ f t ≤ S) :
    ∃ w, HasDerivAt (BoundedPair.turn f) w t ∧
      ‖w‖ ≤ (torqueCost M g.L a*g.L*S)/clearance M g.L f t^3 := by
  have hc := h.cost
  have hp := g.tail.positive ht
  have hS := (nonneg M σ f t).trans hs
  refine ⟨_,BoundedPair.turn_rate g.law (g.inside ht) (g.separation_pos ht),
    (h.torque ht hs).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (g.tail.short t ht).le (by positivity)).trans_eq (by ring)

lemma eccentricity (ht : g.T ≤ t) (hs : size M σ f t ≤ S) :
    ‖response M f t‖ ≤ lenzCost M g.L a*S/clearance M g.L f t^3 := by
  have hp := g.tail.positive ht
  have hS := (nonneg M σ f t).trans hs
  have hk := gm_pos M
  have hc := h.cost
  have hh := mul_pos M.grav M.h₁
  have hL := g.tail.pos
  have h₁ := force_size M hp (g.tail.clear ht)
  have h₂ : ‖Bounds.field M (f t)‖ ≤ 2*(M.G*M.m₁)*g.L/clearance M g.L f t^3 :=
    h₁.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (g.tail.short t ht).le (by positivity)) (by positivity))
  have hf := h.torque ht hs
  rw [←one_smul ℝ (moment _ _)] at hf
  have hb := LongRange.reaction_estimate (y:=pair (deriv f t)) hk hf
  simp only [one_smul] at hb
  have hi := mul_le_mul h₂ (size_le.mp hs).2.1 (norm_nonneg _) (by positivity)
  apply hb.trans
  refine (mul_le_mul_of_nonneg_left (add_le_add hi (mul_le_mul_of_nonneg_left
    (h.speeds ht).2 (by positivity))) (inv_pos.mpr hk).le).trans_eq ?_
  unfold lenzCost
  ring

end Data

end Tidal.Shear

end ThreeBody.Space
