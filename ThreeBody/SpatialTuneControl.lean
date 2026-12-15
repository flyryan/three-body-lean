module

public import ThreeBody.SpatialTuneLaunch

/-! # The eccentricity stays close to its starting axis in all trials -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Shooting.Slow
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt clearance Floor)
open RadialPhase (Leg Frequency Clock lenz pairing instant)
open Tilt (mass initial axis base normal)
variable {D D' : Set ℝ} {Q V P Z : Triple3} {f g : ℝ → Triple3}
  {x y w W U A B C : E} {L v l h θ : ℝ} {p q : ℝ}

open Tilt (base_norm axis_norm pace_min initial_radius initial_offset oblique torque_sign drive factor factor_rate factor_pos)
open RadialPhase (response)

namespace Trial
variable (H : Trial p k D f)
include H

lemma unit_motion (ht : 0 ≤ t) :
    ‖pair (f t)‖*‖pair (deriv f t)‖ ≤ 11/10 := by
  have hh := H.moderate ht
  rw [impulse,norm_smul_of_nonneg (show 0 ≤ lengthAt f t from norm_nonneg _)] at hh
  exact hh

lemma vector_rate (ht : 0 ≤ t) : HasDerivAt (lenz mass f) (response mass f t) t := by
  rcases ht.eq_or_lt with rfl|hu
  · apply RadialPhase.lenz_rate (H.physical le_rfl)
    rw [H.run.position]
    exact Tilt.ordinary
  exact H.leg.vector_deriv hu

lemma radial_shift (ht : 0 ≤ t) :
    ‖response mass f t‖ ≤ 6 / clearance mass 2 f t ^ 3 := by
  have hd := H.tail.positive ht
  have hg := RadialPhase.field_estimate mass hd (H.tail.clear ht)
  have hf : ‖Bounds.field mass (f t)‖ ≤ (11/5)/clearance mass 2 f t^3 := by
    apply hg.trans
    apply div_le_div_of_nonneg_right _ (pow_nonneg hd.le _)
    change 2*(1*1)*lengthAt f t ≤ _
    linarith only [H.short ht]
  apply (RadialPhase.reaction_bound (gm_pos mass) _ _ _).trans
  have hv : 4/gm mass * (‖pair (f t)‖ * ‖pair (deriv f t)‖) ≤ 11/5 := by
    rw [two]
    linarith only [H.unit_motion ht]
  apply (mul_le_mul hv hf (norm_nonneg _) (by norm_num)).trans
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (by norm_num) (pow_pos hd 3).le

lemma eccentric (ht : 0 ≤ t) : ‖lenz mass f t + base‖ ≤ 1/1000 := by
  have h₀ : lenz mass f 0 = (k^2/2-1) • base := by
    have he := congrArg Point.a H.initial_value
    exact he
  have h₁ : ‖lenz mass f 0 + base‖ ≤ 1/10000 := by
    rw [h₀,show (k^2/2-1) • base + base = (k^2/2) • base by module,
      norm_smul_of_nonneg (by positivity),base_norm]
    linarith only [sq_le_sq' (abs_le.mp H.small).1 (abs_le.mp H.small).2]
  have h₂ : ‖lenz mass f t-lenz mass f 0‖ ≤ 1/20000 := by
    have hu := Burrau.displacement (m:=lenz mass f)
      (g₀:=fun u => 4/(clearance mass 2 f u)^2) ht (by
        intro u h
        have hx := H.tail.positive h.1
        have hv := H.tail.speed u h.1
        refine ⟨_,_,H.vector_rate h.1,
          (hasDerivAt_const u (4:ℝ)).div
            ((H.tail.clear_rate H.run.flight h.1).pow 2) (pow_pos hx 2).ne',?_⟩
        apply (H.radial_shift h.1).trans
        field_simp
        norm_num
        have hw := (pace_min H.fast).trans hv.le
        linarith only [hx,mul_le_mul_of_nonneg_left hw hx.le])
    have hw := H.tail.positive ht
    exact hu.trans ((sub_le_self _ (by positivity)).trans
      (by rw [clearance,initial_radius H.run];norm_num))
  rw [show lenz mass f t+base =
    lenz mass f t-lenz mass f 0+(lenz mass f 0+base) by abel]
  exact (norm_add_le _ _).trans ((add_le_add h₂ h₁).trans (by norm_num))

end Trial

end Tidal.Shooting.Slow

end ThreeBody.Space
