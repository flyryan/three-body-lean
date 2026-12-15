module

public import ThreeBody.SpatialShearBudget

/-! # The worst angular error on a compact interval -/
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

def spinFactor (M : Masses) (L v a d : ℝ) := torqueCost M L a*L/(2*v*d^2)
def gain (M : Masses) (L v a d : ℝ) :=
  max (spinFactor M L v a d) (poleCost M L a d/(v*d))

variable {g : Leg M f}
namespace Data
variable (h : Data g σ d q a)
include h

lemma spin_nonneg : 0 ≤ spinFactor M g.L g.v a d :=
  div_nonneg (mul_pos h.cost g.tail.pos).le
    (mul_nonneg (mul_pos two_pos g.tail.pace).le (sq_nonneg _))

lemma gain_nonneg : 0 ≤ gain M g.L g.v a d := h.spin_nonneg.trans (le_max_left _ _)

lemma drift_bound (ht : g.T ≤ t) (hs : ∀ u ∈ Icc g.T t, size M σ f u ≤ S) :
    ‖BoundedPair.turn f t-BoundedPair.turn f g.T‖ ≤ spinFactor M g.L g.v a d*S := by
  have hS := (nonneg M σ f t).trans (hs t (right_mem_Icc.mpr ht))
  have hd := mul_nonneg (mul_pos h.cost g.tail.pos).le hS
  refine (budget (X:=BoundedPair.turn f) (n:=2) hd (by decide) ht h.pos h.clear
    (fun u hu => h.spin_rate hu.1 (hs u hu))).trans_eq ?_
  norm_num [spinFactor]
  ring

lemma pole_bound (ht : g.T ≤ t) (hs : ∀ u ∈ Icc g.T t, size M σ f u ≤ S) :
    ‖errorVec M σ f t-errorVec M σ f g.T‖ ≤ poleCost M g.L a d/(g.v*d)*S := by
  have hS := (nonneg M σ f t).trans (hs t (right_mem_Icc.mpr ht))
  refine (budget (X:=errorVec M σ f) (n:=1) (mul_nonneg h.cost_pos.le hS)
    (by decide) ht h.pos h.clear (fun u hu => h.error_rate hu.1 (hs u hu))).trans_eq ?_
  norm_num
  ring

lemma continuous (ht : g.T ≤ t) : ContinuousAt (size M σ f) t := by
  have hi := (BoundedPair.turn_cont g.law (g.inside ht) (g.separation_pos ht)).norm
  have he := (Beyond.stationary g.law (g.inside ht) (g.separation_pos ht)).continuousAt.norm
  obtain ⟨_,hh,_⟩ := h.error_rate ht le_rfl
  exact he.max (hi.max hh.continuousAt.norm)

lemma peak (ht : g.T ≤ t) (hs : ∀ u ∈ Icc g.T t, size M σ f u ≤ S) :
    size M σ f t ≤ size M σ f g.T + gain M g.L g.v a d*S := by
  obtain ⟨hc,hj,he⟩ := (size_le (σ:=σ) (M:=M) (f:=f) (t:=g.T)).mp le_rfl
  have hS := (nonneg M σ f t).trans (hs t (right_mem_Icc.mpr ht))
  apply size_le.mpr
  rw [fixed (g:=g) ht]
  refine ⟨hc.trans (le_add_of_nonneg_right (mul_nonneg h.gain_nonneg hS)),?_,?_⟩
  · have hd := (h.drift_bound ht hs).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ (poleCost M g.L a d/(g.v*d))) hS)
    unfold gain
    linarith only [hd,hj,norm_sub_norm_le (BoundedPair.turn f t) (BoundedPair.turn f g.T)]
  have hd := (h.pole_bound ht hs).trans (mul_le_mul_of_nonneg_right
    (le_max_right (spinFactor M g.L g.v a d) _) hS)
  unfold gain
  linarith only [hd,he,norm_sub_norm_le (errorVec M σ f t) (errorVec M σ f g.T)]

end Data

end Tidal.Shear

end ThreeBody.Space
