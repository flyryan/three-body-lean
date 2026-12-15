module

public import ThreeBody.SpatialShearAxis

/-! # Reading an angle without dividing by the inner separation -/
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
  {p q t s r T e v L a b c d j k h S A B R σ : ℝ}

lemma line (x u w : E) (σ : ℝ) (hw : ‖w‖ = 1) (hx : 0 < ‖x‖) :
    ‖moment x w‖ ≤ ‖x‖ * (‖u + unitEdge x‖ + ‖u + σ • w‖) := by
  have hi : moment (u+unitEdge x) w - moment (u+σ • w) w = moment (unitEdge x) w := by
    ext i
    fin_cases i <;> simp [moment] <;> ring
  have hb := norm_sub_le (moment (u+unitEdge x) w) (moment (u+σ • w) w)
  rw [hi] at hb
  have h := hb.trans (add_le_add (moment_le _ _) (moment_le _ _))
  rw [hw,mul_one,mul_one,unitEdge,moment_scale,norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hx).le] at h
  exact (inv_mul_le_iff₀ hx).mp h

def sight (M : Masses) (f : ℝ → Triple3) (t : ℝ) := unitEdge (jacobi M f t)
def errorVec (M : Masses) (σ : ℝ) (f : ℝ → Triple3) (t : ℝ) :=
  lenz M f t + σ • sight M f t

lemma cross_size (hp : 0 < separation (f t)) (hy : 0 < ‖jacobi M f t‖)
    (hb : lengthAt f t ≤ L) (hr : lengthAt f t * ‖pair (deriv f t)‖ ≤ a)
    (hj : ‖BoundedPair.turn f t‖ ≤ S) (hw : ‖errorVec M σ f t‖ ≤ S) :
    ‖moment (pair (f t)) (sight M f t)‖ ≤ (L+a/gm M)*S := by
  have hk := gm_pos M
  have hS := (norm_nonneg _).trans hj
  have hx : 0 ≤ lengthAt f t := norm_nonneg _
  rcases hx.eq_or_lt with hz|hz
  · have ha := (mul_nonneg hx (norm_nonneg _)).trans hr
    have hL := hx.trans hb
    rw [show pair (f t) = 0 from norm_eq_zero.mp hz.symm,LongRange.moment_zero_left,norm_zero]
    positivity
  have ho := Ejection.outside_regular hp hz
  have hc := line (pair (f t)) (lenz M f t) (sight M f t) σ (sight_norm hy) hz
  rw [RadialPhase.lenz_regular M ho,RadialPhase.vector_ray hk] at hc
  rw [errorVec,RadialPhase.lenz_regular M ho] at hw
  apply hc.trans
  rw [mul_add,add_mul,add_comm (L*S)]
  apply add_le_add
  · change lengthAt f t * (‖pair (deriv f t)‖*‖BoundedPair.turn f t‖/gm M) ≤ _
    rw [←mul_div_assoc,←mul_assoc,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul hr hj (norm_nonneg _)
      ((mul_nonneg hx (norm_nonneg _)).trans hr)) hk.le
  exact mul_le_mul hb hw (norm_nonneg _) (hx.trans hb)

end Tidal.Shear

end ThreeBody.Space
