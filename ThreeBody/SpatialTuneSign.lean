module

public import ThreeBody.SpatialTuneCone

/-! # One-sided torque control even on launches with collisions -/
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

lemma widening (ht : 0 ≤ t) : 498 + Tilt.pace p * t ≤ clearance mass 2 f t := by
  have h := H.tail.grows t ht
  rw [clearance]
  rw [initial_radius H.run] at h
  linarith only [h]

lemma signed_rate (ht : 0 ≤ t) : HasDerivAt (signed f) (drive (f t)) t :=
  (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 2).hasFDerivAt.comp_hasDerivAt t
    (BoundedPair.turn_rate H.run.flight (H.tail.future ht) (H.tail.apart ht))

lemma aimed (ht : 0 ≤ t) (hr : 0 < lengthAt f t)
    (hi : 20 * |signed f t| ≤ lengthAt f t) : 0 < drive (f t) := by
  have hx : ‖pair (f t) - lengthAt f t • base‖ ≤ lengthAt f t / 8 :=
    (H.inner_direction ht).trans (by linarith only [hi,hr])
  have hy : ‖jacobi mass f t - (500+p*t) • axis‖ ≤ (500+p*t)/32 :=
    (H.outer_direction ht).trans (by linarith only [H.scale_pos ht])
  obtain ⟨hd,he⟩ := oblique hr (H.scale_pos ht) hx hy
  have hs := H.scale_pos ht
  exact torque_sign (H.tail.apart ht) ((by positivity : 0 < 2/5*lengthAt f t*(500+p*t)).trans hd)
    ((by positivity : 0 < 3/5*lengthAt f t*(500+p*t)).trans he)

lemma cube (ht : 0 ≤ t) : 80*(100+t)^2 ≤ clearance mass 2 f t ^ 3 := by
  have he : (100+t)/2 ≤ clearance mass 2 f t := by
    linarith only [H.widening ht,mul_le_mul_of_nonneg_right (pace_min H.fast) ht,ht]
  have hh := mul_le_mul (H.clear ht)
    (pow_le_pow_left₀ (by positivity : 0 ≤ (100+t)/2) he 2) (by positivity) (H.tail.positive ht).le
  linarith only [hh,sq_nonneg (100+t)]

lemma near (ht : 0 ≤ t) (h : lengthAt f t ≤ 20 * |signed f t|) :
    |drive (f t)| ≤ (1/(100+t)^2)*|signed f t| := by
  have hh := BoundedPair.torque_bound mass (H.tail.positive ht) (H.tail.clear ht)
    (show Detection.innerRadius (f t) ≤ lengthAt f t from le_rfl)
  apply ((Shooting.component _ 2).trans hh).trans
  change 2*(1*1)*lengthAt f t ^ 2 / _ ≤ _
  have hp := H.tail.positive ht
  have hv : lengthAt f t < 2 := H.tail.short t ht
  have hf : 0 ≤ lengthAt f t := norm_nonneg _
  have hb : 2*(1*1)*lengthAt f t ^ 2 ≤ 80*|signed f t| := by
    linarith only [mul_le_mul hv.le h hf (by norm_num)]
  apply (div_le_div_of_nonneg_right hb (pow_nonneg hp.le _)).trans
  rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (H.cube ht) (abs_nonneg (signed f t))]

/-- Uniform one-sided bound, including every possible contact. The
torque can change sign. -/
theorem adverse (ht : 0 ≤ t) :
    -(1/(100+t)^2)*|signed f t| ≤ drive (f t) := by
  rcases le_or_gt (lengthAt f t) (20 * |signed f t|) with h|h
  · rw [neg_mul];exact (abs_le.mp (H.near ht h)).1
  exact (mul_nonpos_of_nonpos_of_nonneg (by exact neg_nonpos.mpr (by positivity))
    (abs_nonneg _)).trans (H.aimed ht (lt_of_le_of_lt (by positivity) h) h.le).le

end Trial

end Tidal.Shooting.Slow

end ThreeBody.Space
