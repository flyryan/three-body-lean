module

public import ThreeBody.SpaceFlyoutCoulombMarginalEnergy

/-! # The exact cube-root coefficient in the parabolic escape case -/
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

open Forward (score)
open BoundedPair (binding binding_pos)

/-- Limit of the cube of the score divided by physical time. -/
def cubeRate (M : Masses) (e : ℝ) :=
  3/4 * (binding M * √(2*e))^3 / gm M

lemma cubeRate_pos (M : Masses) (he : 0 < e) : 0 < cubeRate M e := by
  have hh := binding_pos M
  have hp := gm_pos M
  unfold cubeRate
  positivity

theorem cubic (g : Forward M e D f) (hh : j.limit = 0) :
    Tendsto (fun t => score M e f t ^ 3/t) atTop (𝓝 (cubeRate M e)) := by
  have hs := j.positive_scale hh.le
  have hk := gm_pos M
  have hv : Tendsto (fun t => (score M e f t*t)/lengthAt f t^2)
      atTop (𝓝 (binding M * j.speedScale/(3*gm M))) := by
    have hw := (j.growth_ratio g hh).div (j.speed_ratio hh.le) hs.ne'
    rw [show binding M*j.speedScale^2/(3*gm M)/j.speedScale =
      binding M*j.speedScale/(3*gm M) by field_simp] at hw
    apply hw.congr'
    filter_upwards [j.late] with t ht
    rw [Pi.div_apply,score,div_div_eq_mul_div]
    ring
  have h := (hv.pow 3).mul ((j.parabolic hh).pow 2)
  have he : (binding M*j.speedScale/(3*gm M))^3 * (9/2*gm M)^2 = cubeRate M e := by
    rw [cubeRate,j.zero_scale hh,Real.sqrt_sq hs.le]
    field_simp
    ring
  rw [he] at h
  apply h.congr'
  filter_upwards [j.outward hh.ge,j.late] with t ht hu
  have hr := ht.2.1
  have hp := j.pos hu
  field_simp

lemma grows_positive (hh : j.limit = 0) : 0 < e := by
  have ha := sq_pos_of_pos (j.positive_scale hh.le)
  linarith only [ha,j.zero_scale hh]

theorem linear_score (g : Forward M e D f) (hh : j.limit < 0) :
    0 < j.speedScale * (j.speedScale ^ 2 - 2*e) ∧
    Tendsto (fun t => score M e f t/t) atTop
      (𝓝 (j.speedScale * (j.speedScale ^ 2 - 2*e))) := by
  refine ⟨mul_pos (j.positive_scale hh.le) (sub_pos.mpr ?_),j.score_growth g hh.le⟩
  rw [j.squared_scale]
  exact (three_ways j.H j.escapes j.velocity).1.mp (j.stays hh)

end Channel

end Tidal.LongRange

end ThreeBody.Space
