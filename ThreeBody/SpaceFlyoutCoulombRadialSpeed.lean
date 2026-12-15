module

public import ThreeBody.SpaceFlyoutCoulombExtensive

/-! # The asymptotic size for any linearly receding body -/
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

open Detection (rho)
open Forward (score Core split_size)

def speedScale := √(outerMass M) * ‖j.W‖

lemma positive_scale (hh : j.limit ≤ 0) : 0 < j.speedScale :=
  mul_pos (Real.sqrt_pos.mpr (outer_pos M)) (j.hc.trans_le (j.drift hh))

lemma squared_scale : j.speedScale^2 = outerMass M*‖j.W‖^2 := by
  rw [speedScale,mul_pow,Real.sq_sqrt (outer_pos M).le]

lemma far_velocity : Tendsto (fun t => rho M f t / t) atTop (𝓝 ‖j.W‖) := by
  apply j.outer.norm.congr'
  filter_upwards [j.late] with t ht
  rw [norm_smul_of_nonneg (inv_pos.mpr (j.pos ht)).le,inv_mul_eq_div]
  rfl

lemma size_ratio (hx : Tendsto (fun t => lengthAt f t / t) atTop (𝓝 a)) :
    Tendsto (fun t => radiusAt M f t / t) atTop
      (𝓝 (√(innerMass M*a^2+outerMass M*‖j.W‖^2))) := by
  have hs := (((hx.pow 2).const_mul (innerMass M)).add
    ((j.far_velocity.pow 2).const_mul (outerMass M))).sqrt
  apply hs.congr'
  filter_upwards [j.late] with t ht
  rw [div_pow,div_pow,←mul_div_assoc,←mul_div_assoc,←add_div,←split_size,
    Real.sqrt_div (show 0 ≤ inertiaAt M f t from (j.law ht).apart.le),Real.sqrt_sq (j.pos ht).le]
  rfl

lemma core_limit (g : Forward M e D f) (hf : Tendsto (score M e f) atTop atTop)
    (h : Core M f) : j.limit ≤ 0 := by
  by_contra! hp
  have hx := j.linear hp.le
  have hy := j.size_ratio hx
  have hc := Real.sqrt_pos.mpr (mul_pos two_pos hp)
  let A := √(innerMass M*√(2*j.limit)^2+outerMass M*‖j.W‖^2)
  have ha : 0 ≤ A := Real.sqrt_nonneg _
  let b := √(2*j.limit)/(A+1)
  have hb : 0 < b := div_pos hc (by positivity)
  have hlt : √(2*j.limit) ≤ b * A := by
    apply le_of_tendsto_of_tendsto hx (hy.const_mul b)
    filter_upwards [g.compacting hf h hb,j.late] with t ht hu
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right ht.le (j.pos hu).le
  have he : b*(A+1) = √(2*j.limit) := div_mul_cancel₀ _ (by positivity)
  linarith only [hlt,he,hb]

lemma speed_ratio (hh : j.limit ≤ 0) :
    Tendsto (fun t => radiusAt M f t / t) atTop (𝓝 j.speedScale) := by
  simpa only [sq,zero_mul,mul_zero,zero_add,Real.sqrt_mul (outer_pos M).le,
    Real.sqrt_mul_self (norm_nonneg _),speedScale] using j.size_ratio (j.sublinear hh)

lemma zero_scale (hh : j.limit = 0) : 2*e = j.speedScale ^ 2 := by
  rw [squared_scale]
  have hi : j.limit * innerMass M = e - outerMass M * (‖j.W‖^2/2) :=
    div_mul_cancel₀ _ (inner_pos M).ne'
  rw [hh] at hi
  linarith only [hi]

end Channel

end Tidal.LongRange

end ThreeBody.Space
