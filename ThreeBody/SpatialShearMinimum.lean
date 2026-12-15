module

public import ThreeBody.SpatialShearOscillation
public import ThreeBody.SpaceFlyoutRadialTurnTest

/-! # Every ordinary local minimum is a close pass -/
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

namespace Example
open Shooting.Tilt (mass base normal base_norm normal_norm weight gravity)
open Retune (Same shift shift_pair shift_outer)

variable (H : MaximalFlight mass lineUp V D f) (h : Profile p s V)
include H h


open BoundedPair (length_rate curve curve_rate curve_le)

lemma small_minimum (hs : s ≠ 0) (ht : 0 ≤ t) (he : IsLocalMin (lengthAt f) t) :
    lengthAt f t ≤ ‖BoundedPair.turn f t‖^2 := by
  obtain ⟨v,_,hT⟩ := leaves H h
  have ho := (separation_bounds H h hs ht).1
  have hr : 0 < innerRadius (f t) := norm_pos_iff.mpr ((ordinary_edges _).mp ho).2.1
  have hi := hT.future ht
  have hw := H.flight.laws t hi
  by_contra! hl
  have hk : gm mass = 2 := by norm_num [gm,mass]
  have hc : BoundedPair.curve mass (f t) (deriv f t) < 0 := by
    have hj : 2*‖spin (f t) (deriv f t)‖^2 ≤ gm mass*innerRadius (f t) := by
      rw [hk]
      exact mul_le_mul_of_nonneg_left hl.le (by norm_num)
    exact (curve_le hr (hT.short _ ht).le hj ((tide H h ht).trans
      (by rw [hk]; norm_num))).trans_lt (by rw [hk];norm_num)
  have hd := curve_rate H.flight hi ho
  have hp : ∀ᶠ u in 𝓝 t, ∃ k : ℝ, 0 < k ∧
      HasDerivAt (lengthAt f) (k*deriv (lengthAt f) u) u := by
    filter_upwards [H.flight.near hi,Sundman.ordinary_near hw.cont ho] with u hu hs'
    refine ⟨1,one_pos,?_⟩
    rw [one_mul]
    exact (length_rate hu hs').differentiableAt.hasDerivAt
  have hh := RadialPhase.turn_test hd he.deriv_eq_zero hc.ne hp
  have he' : ∀ᶠ u in 𝓝 t, lengthAt f t ≤ lengthAt f u := he
  obtain ⟨u,hlt,hle⟩ := (hh.and (he'.filter_mono nhdsWithin_le_nhds)).exists
  exact hlt.not_ge (mul_nonpos_of_nonpos_of_nonneg hc.le (sub_nonneg.mpr hle))

lemma apsis (hs : s ≠ 0) (ht : 0 ≤ t) (he : IsLocalMin (lengthAt f) t) :
    4*lengthAt f t-6*lengthAt f t^2 ≤ ‖BoundedPair.turn f t‖^2 := by
  obtain ⟨v,_,hT⟩ := leaves H h
  have ho := (separation_bounds H h hs ht).1
  have hr : 0 < lengthAt f t := norm_pos_iff.mpr ((ordinary_edges _).mp ho).2.1
  have hx := he.hasDerivAt_eq_zero (length_rate (H.flight.laws _ (hT.future ht)) ho)
  rw [Early.outward,div_eq_zero_iff] at hx
  have hn : ‖pair (f t)‖ ≠ 0 := hr.ne'
  rw [BoundedPair.turn,spin,moment_norm,hx.resolve_right hn,zero_pow (by decide : 2 ≠ 0),sub_zero]
  have hb := energy_floor H h hs ht
  rw [specific,show gm mass = 2 by norm_num [gm,mass]] at hb
  change -3 ≤ _ - 2/lengthAt f t at hb
  change _ ≤ lengthAt f t^2 * _
  have hh := mul_le_mul_of_nonneg_right hb (sq_nonneg (lengthAt f t))
  rw [sub_mul,show 2/lengthAt f t * lengthAt f t^2 = 2*lengthAt f t by field_simp] at hh
  linarith only [hh]

end Example

end Tidal.Shear

end ThreeBody.Space
