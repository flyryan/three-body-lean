module

public import ThreeBody.SpatialShearWork

/-! # When weak tides force a close visit in each time window -/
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

open BoundedPair (window window_pos length_rate curve_rate curve_le window_big)
variable {g : Leg M f}

/-- A version of the curvature argument valid starting at a given date,
with a checked force bound in place of an unspecified late cutoff. -/
lemma visit (g : Leg M f) (hs : g.T ≤ s)
    (hf : ∀ u ≥ s, ‖Bounds.field M (f u)‖ ≤ gm M/(4*g.L^2)) :
    ∃ t ∈ Ioo s (s+window M g.L), gm M*lengthAt f t ≤ 2*‖BoundedPair.turn f t‖^2 := by
  have hp := window_pos M g.tail.pos
  have hst := lt_add_of_pos_right s hp
  by_contra! hn
  have hc : ContinuousOn (lengthAt f) (Icc s (s+window M g.L)) :=
    fun _ hu => ((pair_cont.continuousAt.comp
      (g.physical (hs.trans hu.1)).cont).norm).continuousWithinAt
  have hw := Ejection.midpoint_bound (k:=gm M/(4*g.L^2)) hst hc (by
    intro u hu
    have ht := hs.trans hu.1.le
    have hr : 0 < lengthAt f u := pos_of_mul_pos_right
      ((mul_nonneg two_pos.le (sq_nonneg _)).trans_lt (hn u hu)) (gm_pos M).le
    have ho := Ejection.outside_regular (g.separation_pos ht) hr
    exact ⟨(length_rate (g.physical ht) ho).differentiableAt,_,
      curve_rate g.law (g.inside ht) ho,
      curve_le hr (g.tail.short _ ht).le (hn u hu).le (hf u hu.1.le)⟩)
  rw [add_sub_cancel_left] at hw
  have hmid : lengthAt f ((s+(s+window M g.L))/2) < g.L :=
    g.tail.short _ (by linarith only [hs,hp])
  have ha : 0 ≤ lengthAt f s := norm_nonneg _
  have hb : 0 ≤ lengthAt f (s+window M g.L) := norm_nonneg _
  linarith only [window_big M g.tail.pos,hw,hmid,ha,hb]

end Tidal.Shear

end ThreeBody.Space
