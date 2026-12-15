module

public import ThreeBody.SpaceFlyoutCoulombParts

/-! # At zero energy a sufficiently large outward virial certifies escape -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace Forward
variable (j : Forward M e D f)

open Detection (rho innerRadius outerRadius)
open Ejection (near_pair)
open BoundedPair (binding binding_pos)

open Ejection (radialSpeed)
open RadialPhase (pairing)


def threshold (M : Masses) :=
  max (8 * innerMass M * Ejection.weight M * gap M) (4*border M)

lemma positive_work {q w R d U m : ℝ} (hm : 0 < m) (hr : 0 < R) (hd : 0 < d)
    (hs : d = w + m * (q*R)) (hw : 4 * w^2 < d^2)
    (hu : 16*m*U*R < d^2) : 0 < q ∧ 4*U < m*q^2*R := by
  have hh : 2*w < d :=
    lt_of_not_ge fun h => hw.not_ge (by linarith only [pow_le_pow_left₀ hd.le h 2])
  have hx : d < 2*(m*(q*R)) := by linarith only [hh,hs]
  refine ⟨pos_of_mul_pos_left (pos_of_mul_pos_right (show 0 < m*(q*R) by
    linarith only [hd,hx]) hm.le) hr.le,?_⟩
  apply lt_of_mul_lt_mul_left _ (mul_pos hm hr).le
  linarith only [hu,pow_le_pow_left₀ hd.le hx.le 2]

include j

lemma outer_le (ht : 0 ≤ t) :
    √(outerMass M) * rho M f t ≤ radiusAt M f t := by
  apply le_of_sq_le_sq _ (j.rad_pos ht).le
  rw [mul_pow,Real.sq_sqrt (outer_pos M).le,j.rad_sq ht,split_size]
  exact le_add_of_nonneg_left (mul_nonneg (inner_pos M).le (sq_nonneg _))

lemma test_work (ht : 0 ≤ t) (he : e = 0) (hr : lengthAt f t ≤ gap M*radiusAt M f t)
    (hb : threshold M < score M e f t) :
    4*innerWork M f t^2 < dilationAt M f t^2 ∧
    16*outerMass M*Ejection.weight M*rho M f t < dilationAt M f t^2 := by
  have hi := j.rad_pos ht
  have hs : lengthAt f t ≤ separation (f t) := by
    linarith only [hr,j.far_sep ht hr,mul_pos (gap_pos M) hi]
  have hw := j.work_bound ht hs
  have h := j.identity ht
  rw [he] at hw h hb
  have hh := Ejection.weight_pos M
  have ho := outer_pos M
  obtain ⟨hb₁,hb₂⟩ := max_lt_iff.mp hb
  constructor
  · linarith only [h,hw,mul_lt_mul_of_pos_right hb₁ hi,
      mul_le_mul_of_nonneg_left hr (mul_pos (inner_pos M) hh).le]
  have hy := mul_le_mul_of_nonneg_left (j.outer_le ht)
    (mul_pos (Real.sqrt_pos.mpr ho) hh).le
  unfold border at hb₂
  have hh' := mul_lt_mul_of_pos_right hb₂ hi
  rw [show √(outerMass M)*Ejection.weight M*(√(outerMass M)*rho M f t) =
      outerMass M*Ejection.weight M*rho M f t by
    rw [mul_mul_mul_comm,←sq,Real.sq_sqrt ho.le,mul_assoc]] at hy
  linarith only [h,hy,hh']

theorem zero_signal (ht : 0 ≤ t) (he : e = 0) (hd : 0 < dilationAt M f t)
    (hr : lengthAt f t ≤ gap M*radiusAt M f t)
    (hb : threshold M < score M e f t) :
    BoundedPair.Signal M e f t := by
  have hs := j.far_enough ht hr
  have hp := mul_pos (gap_pos M) (j.rad_pos ht)
  have ha := core_away M hp hr hs
  have hy : 0 < rho M f t := by linarith only [hs,hp]
  obtain ⟨hw,hu⟩ := j.test_work ht he hr hb
  obtain ⟨hv,hv'⟩ := positive_work (outer_pos M) hy hd (j.work_split ht ha hy) hw hu
  have ht' : 4*Ejection.weight M < (outerMass M*radialSpeed M f t^2 - 2*e)*rho M f t := by
    rwa [he,mul_zero,sub_zero]
  refine ⟨?_,hv,fast_from_surplus M j.energy hy ht',ht'⟩
  change 2*lengthAt f t < rho M f t
  linarith only [hp,hr,hs]

theorem zero_tight (he : e = 0) (hf : Tendsto (score M e f) atTop atTop)
    (h : Core M f) : Outcome D f := by
  obtain ⟨t,⟨ht,hd⟩,hr,hb⟩ := (((eventually_ge_atTop (0:ℝ)).and j.expanding).and
    (h.and (hf.eventually (eventually_gt_atTop (threshold M))))).exists
  exact (j.zero_signal ht he hd hr hb).outcome j.law (j.here ht)

end Forward

end Tidal.LongRange

end ThreeBody.Space
