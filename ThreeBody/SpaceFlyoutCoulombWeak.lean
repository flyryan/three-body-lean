module

public import ThreeBody.SpaceFlyoutCoulombCone

/-! # Tidal work on a finite or vanishing separation slope -/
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

def size := 2*(M.G*M.m₁)/j.c^3

lemma size_pos : 0 < j.size :=
  div_pos (mul_pos two_pos (mul_pos M.grav M.h₁)) (pow_pos j.hc _)

lemma tide (ht : j.T ≤ t) :
    ‖Bounds.field M (f t)‖ ≤ j.size * lengthAt f t / t^3 := by
  apply (RadialPhase.field_estimate M (mul_pos j.hc (j.pos ht)) (j.sep t ht)).trans
  apply le_of_eq
  unfold size lengthAt Detection.innerRadius
  rw [mul_pow]
  ring

lemma work (ht : j.T ≤ t) :
    |Detection.effect M f t| ≤ j.size * (lengthAt f t/t)^2/t := by
  refine (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (j.tide ht) (norm_nonneg _)).trans ?_)
  apply le_of_eq
  change lengthAt f t * _ = _
  ring

include j in
lemma workplace : Tendsto (Detection.effect M f) atTop (𝓝 0) := by
  let v := √(2*j.limit) + 1
  have hv : 0 < v := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one
  have hw : 2*j.limit < v^2 := (Real.sqrt_lt' hv).mp (lt_add_one _)
  refine squeeze_zero_norm' (a:=fun t => j.size*v^2/t) ?_
    (tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [j.late,j.cone_eventual hv hw] with t ht hi
  have hp := j.pos ht
  rw [Real.norm_eq_abs]
  exact (j.work ht).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hp.le)
        ((div_lt_iff₀ hp).mpr hi).le _) j.size_pos.le) hp.le)

lemma mild (hh : j.limit ≤ 0) :
    Tendsto (fun t => lengthAt f t * Detection.effect M f t) atTop (𝓝 0) := by
  have hc := ((j.sublinear hh).pow 3).const_mul j.size
  rw [zero_pow (by decide : 3 ≠ 0),mul_zero] at hc
  refine squeeze_zero_norm' ?_ hc
  filter_upwards [j.late] with t ht
  have hr : 0 ≤ lengthAt f t := norm_nonneg _
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hr]
  exact (mul_le_mul_of_nonneg_left (j.work ht) hr).trans (le_of_eq (by ring))

lemma discrepancy (hh : j.limit ≤ 0) :
    Tendsto (fun t => lengthAt f t*(instant M e f t - j.limit)) atTop (𝓝 0) := by
  have hc := (j.sublinear hh).mul_const j.cost
  rw [zero_mul] at hc
  refine squeeze_zero_norm' ?_ hc
  filter_upwards [j.energy_cost] with t ht
  have hr : 0 ≤ lengthAt f t := norm_nonneg _
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hr]
  exact (mul_le_mul_of_nonneg_left ht hr).trans (le_of_eq (by ring))

def residual (M : Masses) (e : ℝ) (f : ℝ → Triple3) (t : ℝ) :=
  2*instant M e f t + Detection.effect M f t

lemma vanishes (hh : j.limit = 0) :
    Tendsto (fun t => lengthAt f t * residual M e f t) atTop (𝓝 0) := by
  have hd := j.discrepancy hh.le
  rw [hh] at hd
  simpa only [sub_zero,zero_mul,mul_zero,add_zero,residual,mul_add,←mul_assoc,
    mul_comm (lengthAt f _) 2] using ((hd.const_mul 2).add (j.mild hh.le))

lemma remains : Tendsto (residual M e f) atTop (𝓝 (2*j.limit)) := by
  have h := (j.energy.const_mul 2).add j.workplace
  rw [add_zero] at h
  exact h

end Channel

end Tidal.LongRange

end ThreeBody.Space
