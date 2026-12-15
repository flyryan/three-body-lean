module

public import ThreeBody.SpaceFlyoutLinkBand

/-! # Small bounded oscillator state despite unbounded physical velocities -/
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

namespace Trial
variable (g : Trial p k D f)
include g

lemma impulse_sq (ht : 0 ≤ t) :
    ‖impulse f t‖^2 = 2 * instant mass g.leg.e f t * lengthAt f t ^ 2 + 4*lengthAt f t := by
  have hr : 0 ≤ lengthAt f t := norm_nonneg _
  rw [impulse,norm_smul_of_nonneg hr,mul_pow]
  rcases hr.eq_or_lt with h|h
  · rw [←h];ring
  have ho := Ejection.outside_regular (g.tail.apart ht) h
  have he := RadialPhase.instant_eq (g.leg.physical (t:=t) ht) ho
  rw [he,specific,show gm mass = 2 by norm_num [gm,Tilt.mass],show ‖pair (f t)‖ =
    lengthAt f t from rfl]
  field_simp
  ring

lemma oval (ht : 0 ≤ t) :
    ‖impulse f t‖^2 + 19/5*(lengthAt f t)^2 ≤ 4*lengthAt f t := by
  rw [g.impulse_sq ht]
  linarith only [mul_le_mul_of_nonneg_right (g.energy ht).2 (sq_nonneg (lengthAt f t))]

lemma short (ht : 0 ≤ t) : lengthAt f t ≤ 11/10 := by
  by_contra! hh
  nlinarith only [g.oval ht,hh,sq_nonneg ‖impulse f t‖]

lemma moderate (ht : 0 ≤ t) : ‖impulse f t‖ ≤ 11/10 := by
  apply le_of_sq_le_sq _ (by norm_num)
  linarith only [g.oval ht,sq_nonneg (lengthAt f t-10/19)]

lemma radial (ht : 0 ≤ t) : |pairing f t| ≤ 11/10 := by
  have h := g.moderate ht
  rw [impulse,norm_smul_of_nonneg (show 0 ≤ lengthAt f t from norm_nonneg _)] at h
  exact (abs_real_inner_le_norm _ _).trans h

lemma small_effect (ht : 0 ≤ t) : |Detection.effect mass f t| ≤ 1/100 := by
  have h := RadialPhase.field_estimate mass (by norm_num : (0:ℝ)<498) (g.separated ht)
  rw [show mass.G*mass.m₁=1 by norm_num [Tilt.mass]] at h
  apply (abs_real_inner_le_norm _ _).trans
  have hx : ‖pair (f t)‖ ≤ 11/10 := g.short ht
  exact (mul_le_mul hx h (norm_nonneg _) (by norm_num)).trans (by linarith only [hx])

lemma height_rate (ht : 0 ≤ t) :
    49/50*p ≤ ⟪axis,deriv (jacobi mass f) t⟫ := by
  have hd := abs_real_inner_le_norm axis (deriv (jacobi mass f) t - p • axis)
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,Tilt.axis_norm,
    one_mul] at hd
  have hq := (abs_le.mp (hd.trans (g.course ht))).1
  have hh : 1/(70*p) ≤ 1/70 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [g.fast])
  linarith only [g.fast,hq,hh]

end Trial

end Slow

end Shooting
end Tidal

end ThreeBody.Space
