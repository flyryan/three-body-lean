module

public import ThreeBody.SpatialTuneAccumulation
public import ThreeBody.SpatialAverageExample

/-! # An exact accumulation law in final-spin coordinates -/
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

namespace Curve
variable {φ : ℝ → ℝ} (H : Curve φ) {n m : ℕ}
include H

lemma residual_radius (n : ℕ) :
    H.contact n-H.tuned ≤ 120/(n+1:ℝ)^2 := by
  apply (H.finite_error n).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [Nat.cast_nonneg (α:=ℝ) n,sq_nonneg (n:ℝ)]

lemma small_remainder (F : Sweep (φ H.tuned) H.tuned) :
    Tendsto (fun n => F.date n^2 * (target (φ (H.contact n)) (H.contact n)+F.reading n))
      atTop (𝓝 0) := by
  have ha : Tendsto Sweep.widthAt atTop atTop :=
    tendsto_atTop_add_const_left _ _
      ((tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop
        (by norm_num : (0:ℝ)<9/20))
  apply squeeze_zero_norm _ (ha.const_div_atTop (17280:ℝ))
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
  apply (mul_le_mul_of_nonneg_left (H.matching F n) (sq_nonneg _)).trans
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by unfold Sweep.widthAt;positivity)
  have hs := pow_le_pow_left₀ (F.date_pos n).le (F.date_range n).2 2
  have hd := sub_pos.mpr (H.above n)
  have hk := (le_div_iff₀ (by positivity)).mp (H.residual_radius n)
  linarith only [hk,mul_le_mul_of_nonneg_right hs hd.le]

lemma momentum (F : Sweep (φ H.tuned) H.tuned) {L : ℝ}
    (hr : Average.Realization (φ H.tuned) H.tuned e F.D F.f L) :
    Tendsto (fun n => F.date n^2 * (-F.reading n)) atTop (𝓝 (2*√L)) := by
  obtain ⟨l,θ,W,d,m,rfl⟩ := hr.formula
  have hh := m.law.spin.norm.comp F.increasing_time
  have he : 2 * √(Average.depth mass (2 / l ^ 2) W d) =
      ‖Average.coefficient mass (2/l^2) W d‖ := by
    rw [Average.depth,show gm mass = 2 by norm_num [mass,gm],
      Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),
      show Real.sqrt (2*2)=2 by rw [←sq,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]]
    ring
  rw [he]
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (F.date n)),
    F.trial.norm_spin (F.date_pos n).le,abs_of_neg ((H.chosen F).negative (F.date_pos n).le)]
  rfl

theorem asymptotic (F : Sweep (φ H.tuned) H.tuned) {L : ℝ}
    (hr : Average.Realization (φ H.tuned) H.tuned e F.D F.f L) :
    Tendsto (fun n => F.date n^2 * target (φ (H.contact n)) (H.contact n))
      atTop (𝓝 (2*√L)) := by
  have hh := (H.small_remainder F).add (H.momentum F hr)
  rw [zero_add] at hh
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  ring

end Curve

end Tidal.Shooting.Slow

end ThreeBody.Space
