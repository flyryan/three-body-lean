module

public import ThreeBody.SpatialTuneScale

/-! # Two-sided inverse-square bounds in the original launch variable -/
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

theorem window (F : Sweep (φ H.tuned) H.tuned) :
    ∀ᶠ n in atTop,
      39/100 ≤ φ H.tuned^3 * F.date n^2 * (H.contact n-H.tuned) ∧
      φ H.tuned^3 * F.date n^2 * (H.contact n-H.tuned) ≤ 1/2 := by
  obtain ⟨L,hr⟩ := Average.realize (H.chosen F)
  have hp : 0 < φ H.tuned := zero_lt_one.trans_le hr.speed
  have hl := hr.positive
  have hlw : 2/5 ≤ φ H.tuned^3 * (2*√L) ∧ φ H.tuned^3 * (2*√L) < 49/100 := by
    have he : (φ H.tuned^3 * (2*√L))^2 = 4*(φ H.tuned^6*L) := by
      rw [mul_pow,mul_pow,Real.sq_sqrt hl.le];ring
    have hpos : 0 < φ H.tuned^3 * (2*√L) := by positivity
    constructor
    · nlinarith only [hr.scale.1,he,hpos]
    nlinarith only [hr.scale.2,he]
  have hn := (H.asymptotic F hr).const_mul (φ H.tuned^3)
  have lo : 399/1000 < φ H.tuned^3 * (2*√L) := by linarith only [hlw.1]
  filter_upwards [hn.eventually (Ioo_mem_nhds lo hlw.2)] with n h
  have ht := H.limit.growth (H.index n).1 H.result.1 (H.above n).le
  rw [H.result.2,sub_zero] at ht
  have hg : 0 ≤ φ H.tuned^3 * F.date n^2 := by positivity
  constructor
  · linarith only [h.1,mul_le_mul_of_nonneg_left ht.2 hg]
  linarith only [h.2,mul_le_mul_of_nonneg_left ht.1 hg]

theorem inverse_square :
    ∀ᶠ n : ℕ in atTop, 1/100 ≤ φ H.tuned^3 * ((n:ℝ)+1)^2 * (H.contact n-H.tuned) ∧
      φ H.tuned^3 * ((n:ℝ)+1)^2 * (H.contact n-H.tuned) ≤ 8 := by
  obtain ⟨F⟩ := H.pull H.result.1
  filter_upwards [H.window F] with n h
  have hp : 0 < φ H.tuned := zero_lt_one.trans_le (H.fast H.tuned)
  have hd := sub_pos.mpr (H.above n)
  have hg : 0 ≤ φ H.tuned^3 * (H.contact n-H.tuned) := by positivity
  constructor
  · have hb := pow_le_pow_left₀ (F.date_pos n).le (F.date_range n).2 2
    linarith only [h.1,mul_le_mul_of_nonneg_left hb hg]
  have ha := pow_le_pow_left₀ (by positivity) (F.date_range n).1 2
  linarith only [h.2,mul_le_mul_of_nonneg_left ha hg]

end Curve

end Tidal.Shooting.Slow

end ThreeBody.Space
