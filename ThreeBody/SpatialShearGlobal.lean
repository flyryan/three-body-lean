module

public import ThreeBody.SpatialShearGain

/-! # A uniform lower bound on every future separation -/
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


theorem uniform (hx : gain M g.L g.v a d < 1) (ht : g.T ≤ t) :
    size M σ f t ≤ size M σ f g.T/(1-gain M g.L g.v a d) := by
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht)
    (show ContinuousOn (size M σ f) (Icc g.T t) from
      fun _ hs => (h.continuous hs.1).continuousWithinAt)
  have hp := h.peak (t:=u) (S:=size M σ f u) hu.1
    (fun _ hs => hm ⟨hs.1,hs.2.trans hu.2⟩)
  apply (show size M σ f t ≤ size M σ f u from hm (right_mem_Icc.mpr ht)).trans
  exact (le_div_iff₀ (sub_pos.mpr hx)).mpr (by linarith only [hp])

theorem variation (hx : gain M g.L g.v a d < 1) (ht : g.T ≤ t) :
    ‖BoundedPair.turn f t-BoundedPair.turn f g.T‖ ≤
      spinFactor M g.L g.v a d*(size M σ f g.T/(1-gain M g.L g.v a d)) :=
  h.drift_bound ht (fun _ hu => h.uniform hx hu.1)

lemma spin_square (ht : g.T ≤ t) : ‖BoundedPair.turn f t‖^2 ≤ lengthAt f t*q := by
  have hr : 0 ≤ lengthAt f t := norm_nonneg _
  apply (pow_le_pow_left₀ (norm_nonneg _) (moment_le (pair (f t)) (pair (deriv f t))) 2).trans
  change (lengthAt f t * _)^2 ≤ _
  rw [mul_pow,sq (lengthAt _ _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.speeds ht).1 hr

/-- A single margin, tested at the initial observation, works forever.
The other two distances are independently bounded by the clearance. -/
theorem safe (hx : gain M g.L g.v a d < 1) (hj : 0 < j)
    (hb : j + spinFactor M g.L g.v a d*(size M σ f g.T/(1-gain M g.L g.v a d)) ≤
      ‖BoundedPair.turn f g.T‖) (ht : g.T ≤ t) :
    Sundman.ordinary (f t) ∧ d ≤ separation (f t) ∧ j ≤ ‖BoundedPair.turn f t‖ ∧
      j^2 ≤ lengthAt f t*q := by
  have hc := h.variation hx ht
  rw [norm_sub_rev] at hc
  have hl : j ≤ ‖BoundedPair.turn f t‖ := by
    linarith only [hb,hc,norm_sub_norm_le (BoundedPair.turn f g.T) (BoundedPair.turn f t)]
  have hr := (pow_le_pow_left₀ hj.le hl 2).trans (h.spin_square ht)
  have hp : 0 < lengthAt f t := by
    rcases (show 0 ≤ lengthAt f t from norm_nonneg _).eq_or_lt with hz|hz
    · rw [←hz,zero_mul] at hr
      exact False.elim ((pow_pos hj 2).not_ge hr)
    exact hz
  exact ⟨Ejection.outside_regular (g.separation_pos ht) hp,
    (h.lower ht).trans (g.tail.clear ht),hl,hr⟩

end Data

end Tidal.Shear

end ThreeBody.Space
