module

public import ThreeBody.SpaceFlyoutCoulombQuotient

/-! # Exact leading rates in the two unbounded cases -/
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

lemma dilation_ratio (hh : 0 ≤ j.limit) :
    Tendsto (fun t => pairing f t/t) atTop (𝓝 (2*j.limit)) := by
  have hi := j.remains.add ((j.leaves hh).const_div_atTop (gm M))
  rw [add_zero] at hi
  exact ratio ((j.outward hh).mono fun _ ht => ht.2.2.2) hi

lemma quadratic (hh : 0 ≤ j.limit) :
    Tendsto (fun t => lengthAt f t^2/t^2) atTop (𝓝 (2*j.limit)) := by
  apply quotient (q:=fun t : ℝ => t^2) (tendsto_pow_atTop (by decide : 2 ≠ 0)) _
    (j.dilation_ratio hh)
  filter_upwards [eventually_gt_atTop j.T] with t ht
  have hp := j.pos ht.le
  refine ⟨2*t,(mul_pos two_pos hp).le,?_,?_⟩
  · convert! (hasDerivAt_id' t).pow 2 using 1
    norm_num
  convert! j.squared ht using 1
  field_simp

lemma linear (hh : 0 ≤ j.limit) :
    Tendsto (fun t => lengthAt f t/t) atTop (𝓝 (√(2*j.limit))) := by
  apply (j.quadratic hh).sqrt.congr'
  filter_upwards [j.late] with t ht
  rw [←div_pow,Real.sqrt_sq (div_nonneg (show 0 ≤ lengthAt f t from norm_nonneg _) (j.pos ht).le)]

lemma inverse_radius (hh : j.limit = 0) :
    Tendsto (fun t => pairing f t ^ 2 / lengthAt f t) atTop (𝓝 (2*gm M)) := by
  have hi := ((j.vanishes hh).add_const (gm M)).const_mul 2
  rw [zero_add] at hi
  apply quotient (j.leaves hh.ge) _ hi
  filter_upwards [j.outward hh.ge] with t ht
  obtain ⟨hp,hr,hd,hv⟩ := ht
  refine ⟨_,(div_pos hp hr).le,hd,?_⟩
  convert! hv.pow 2 using 1
  norm_num
  field_simp

lemma marginal_speed (hh : j.limit = 0) :
    Tendsto (fun t => pairing f t / √(lengthAt f t)) atTop (𝓝 (√(2*gm M))) := by
  apply (j.inverse_radius hh).sqrt.congr'
  filter_upwards [j.outward hh.ge] with t ht
  rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq ht.1.le]

lemma marginal_rate (hh : j.limit = 0) :
    Tendsto (fun t => (lengthAt f t * √(lengthAt f t))/t) atTop
      (𝓝 (3/2*√(2*gm M))) := by
  apply ratio _ ((j.marginal_speed hh).const_mul (3/2))
  filter_upwards [j.outward hh.ge] with t ht
  obtain ⟨_,hr,hd,_⟩ := ht
  convert! hd.mul (hd.sqrt hr.ne') using 1
  have hy := Real.sqrt_pos.mpr hr
  field_simp
  rw [Real.sq_sqrt hr.le]
  ring

theorem parabolic (hh : j.limit = 0) :
    Tendsto (fun t => lengthAt f t ^ 3 / t^2) atTop (𝓝 (9/2*gm M)) := by
  have he := (j.marginal_rate hh).pow 2
  rw [mul_pow,Real.sq_sqrt (mul_pos two_pos (gm_pos M)).le,
    show (3/2:ℝ)^2*(2*gm M)=9/2*gm M by ring] at he
  apply he.congr
  intro t
  rw [div_pow,mul_pow,Real.sq_sqrt (show 0 ≤ lengthAt f t from norm_nonneg _),pow_succ _ 2]

end Channel

end Tidal.LongRange

end ThreeBody.Space
