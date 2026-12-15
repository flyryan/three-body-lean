module

public import ThreeBody.SpatialShearData

/-! # Two ways to check the speed bound before computing the orbit -/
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

lemma loose (g : Leg M f) (h : BoundedPair.allowance M g.e g.L
    (clearance M g.L f g.T) ≤ q) (t : ℝ) (ht : g.T ≤ t) :
    lengthAt f t * ‖pair (deriv f t)‖^2 ≤ q :=
  (g.pair_rate ht).trans h

/-- No loss for a large positive energy carried away by the third body. -/
lemma sharp (g : Leg M f) (hd : 0 < d) (hc : d ≤ clearance M g.L f g.T)
    (hb : outerMass M * Detection.gravity M / d ≤ BoundedPair.binding M / g.L)
    (t : ℝ) (ht : g.T ≤ t) :
    lengthAt f t * ‖pair (deriv f t)‖^2 ≤ 2*gm M := by
  have hi := inner_pos M
  have hk := gm_pos M
  rcases (show 0 ≤ lengthAt f t from norm_nonneg _).eq_or_lt with hz|hz
  · rw [←hz,zero_mul]; positivity
  have ho := Ejection.outside_regular (g.separation_pos ht) hz
  obtain ⟨he,hv,_⟩ := (g.physical ht).regular ho
  rw [Masses.energyOf,Flyout.kinetic_identity] at he
  have hl : d ≤ separation (f t) := by
    refine le_trans hc (le_trans ?_ (g.tail.clear ht))
    unfold clearance
    linarith only [g.tail.grows t ht,mul_nonneg g.tail.pace.le (sub_nonneg.mpr ht)]
  have hw : g.v ≤ ‖Flyout.offset M (deriv f t)‖ := by
    have hp := g.tail.speed _ ht
    have hw' : deriv (jacobi M f) t = Flyout.offset M (deriv f t) :=
      (Flyout.offset_deriv M hv.hasDerivAt).deriv
    rw [radialSpeed,hw'] at hp
    exact hp.le.trans ((le_abs_self _).trans (Early.projection _ _ (g.radius ht)))
  have hW := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ g.tail.pace.le hw 2) (outer_pos M).le
  have hx := BoundedPair.binding_le M hd hl
  have hh : innerMass M * ‖pair (deriv f t)‖^2 ≤
      2*BoundedPair.binding M / innerRadius (f t) := by
    rw [mul_div_assoc]
    have hroom := g.tail.room
    rw [mul_div_assoc] at hroom
    linarith only [he,hW,hx,hb,hroom]
  have hm : BoundedPair.binding M = innerMass M * gm M := by
    have hw := add_pos M.h₂ M.h₃
    unfold BoundedPair.binding innerMass gm
    field_simp
  rw [hm] at hh
  have hx' := (le_div_iff₀ (show 0 < innerRadius (f t) from hz)).mp hh
  unfold lengthAt
  apply le_of_mul_le_mul_left _ hi
  linarith only [hx']

end Tidal.Shear

end ThreeBody.Space
