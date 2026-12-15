module

public import ThreeBody.SpatialTuneOrder

/-! # The collision sequence has a single accumulation point -/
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

lemma finite_error (n : ℕ) :
    H.contact n-H.tuned ≤ 6/(498+9/40*((n:ℝ)+1))^2 := by
  obtain ⟨F⟩ := H.pull (H.index n).1
  have hd := F.late_bound n
  rw [H.root F,sub_zero] at hd
  have he := (H.limit.growth (H.index n).1 H.result.1 (H.above n).le).1
  rw [H.result.2,sub_zero] at he
  have hz : 0 < 1/(498+9/40*((n:ℝ)+1))^2 := by positivity
  rw [div_eq_mul_inv] at hd hz ⊢
  linarith only [he,(abs_le.mp hd).2,hz]

/-- The collision-producing launches decrease to the unique collision-free
launch whose separations have zero lower limit. -/
theorem accumulates : Tendsto H.contact atTop (𝓝 H.tuned) := by
  have ha : Tendsto (fun n : ℕ => 498+9/40*((n:ℝ)+1)) atTop atTop :=
    tendsto_atTop_add_const_left _ _
      ((tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop
        (by norm_num : (0:ℝ)<9/40))
  have hb := (((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp ha).const_div_atTop (6:ℝ))
  have hc : Tendsto (fun n => H.contact n-H.tuned) atTop (𝓝 0) :=
    squeeze_zero (fun n => (sub_pos.mpr (H.above n)).le) H.finite_error hb
  simpa using hc.add_const H.tuned

/-- The finite and infinite spin responses differ by a fraction of
the launch error which tends uniformly to zero. -/
theorem matching (F : Sweep (φ H.tuned) H.tuned) (n : ℕ) :
    |target (φ (H.contact n)) (H.contact n) + F.reading n| ≤
       4*(H.contact n-H.tuned)/Sweep.widthAt n := by
  have he := (H.response n (H.index n).1 H.result.1).2
  rw [(H.index n).2,F.measure_eq,H.result.2,sub_zero,
    abs_of_pos (sub_pos.mpr (H.above n)),
    show 0-F.reading n - target _ _ = -(target (φ (H.contact n)) (H.contact n)+F.reading n)
      by ring,abs_neg] at he
  exact he

end Curve

end Tidal.Shooting.Slow

end ThreeBody.Space
