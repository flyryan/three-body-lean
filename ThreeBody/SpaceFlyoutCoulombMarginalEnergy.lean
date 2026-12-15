module

public import ThreeBody.SpaceFlyoutCoulombVelocityScore

/-! # Two ordinary asymptotic ratios on the borderline channel -/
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
open RadialPhase (instant outside pairing)
open Flyout (innerMass outerMass inner_pos outer_pos left right left_pos right_pos)
open Detection (positive_gravity)
open Ejection (Ejected)
variable {h u : ℝ}

namespace Channel
variable (j : Channel M e D f)

open Forward (score near_potential)
open BoundedPair (binding binding_pos)

lemma potential_product (hh : j.limit = 0) :
    Tendsto (fun t => M.binding (f t) * lengthAt f t) atTop (𝓝 (binding M)) := by
  have hu := ((j.sublinear hh.le).const_mul
    (outerMass M * Detection.gravity M / j.c)).const_add (binding M)
  rw [mul_zero,add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [j.outward hh.ge] with t h
    exact (div_le_iff₀ h.2.1).mp (near_potential M (f t))
  filter_upwards [j.outward hh.ge,j.late] with t h ht
  have hp := j.pos ht
  have hr := h.2.1
  have he : M.binding (f t) ≤ binding M / lengthAt f t +
      outerMass M * Detection.gravity M / (j.c*t) :=
    BoundedPair.binding_le M (mul_pos j.hc hp) (j.sep t ht)
  refine (mul_le_mul_of_nonneg_right he hr.le).trans (le_of_eq ?_)
  have hc := j.hc
  field_simp

lemma pairing_product (hh : j.limit = 0) :
    Tendsto (fun t => lengthAt f t * pairing f t/t) atTop (𝓝 (3*gm M)) := by
  have hk := gm_pos M
  have hs := (j.marginal_rate hh).mul (j.marginal_speed hh)
  rw [mul_assoc,←sq,Real.sq_sqrt (by positivity),
    show 3/2*(2*gm M)=3*gm M by ring] at hs
  apply hs.congr'
  filter_upwards [j.outward hh.ge] with t ht
  have hy := Real.sqrt_pos.mpr ht.2.1
  field_simp

lemma score_derivative (g : Forward M e D f) (hh : j.limit = 0) :
    Tendsto (fun t => M.binding (f t)*dilationAt M f t/pairing f t) atTop
      (𝓝 (binding M * j.speedScale ^ 2/(3*gm M))) := by
  have hk := gm_pos M
  apply (((j.potential_product hh).mul (j.work_rate g hh.le)).div
    (j.pairing_product hh) (by positivity)).congr'
  filter_upwards [j.late,j.outward hh.ge] with t ht h
  have hp := j.pos ht
  have hr := h.2.1
  rw [Pi.div_apply]
  field_simp

lemma growth_ratio (g : Forward M e D f) (hh : j.limit = 0) :
    Tendsto (fun t => (dilationAt M f t^2-2*e*inertiaAt M f t)/lengthAt f t^2) atTop
      (𝓝 (binding M * j.speedScale ^ 2/(3*gm M))) := by
  have hi := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (j.leaves hh.ge)
  apply quotient (q:=fun t => lengthAt f t^2) hi _ (j.score_derivative g hh)
  filter_upwards [eventually_gt_atTop j.T,j.outward hh.ge] with t ht h
  have hp := (j.pos ht.le).le
  have hx := h.1
  refine ⟨_,(mul_pos two_pos hx).le,j.squared ht,?_⟩
  have hv := ((g.dil_rate hp (j.ordinary ht.le h.2.1)).pow 2).sub
    ((g.size_rate hp).const_mul (2*e))
  convert! hv using 1
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp
  ring

end Channel

end Tidal.LongRange

end ThreeBody.Space
