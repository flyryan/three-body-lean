module

public import ThreeBody.SpaceFlyoutCoulombRadialSpeed

/-! # The linear coefficient of the score on a sublinear channel -/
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

open Forward (innerWork score)
open Detection (rho)

lemma inner_small (g : Forward M e D f) (hh : j.limit ≤ 0) :
    Tendsto (fun t => innerWork M f t / t) atTop (𝓝 0) := by
  have hs := j.sublinear hh
  have ht := (((hs.pow 2).const_mul (2*e)).add
    ((hs.div_atTop tendsto_id).const_mul (2*Ejection.weight M))).const_mul (innerMass M)
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero] at ht
  have he : Tendsto (fun t => (innerWork M f t/t)^2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards [j.late,hs.eventually_lt_const j.hc] with t hT hl
    have hp := j.pos hT
    have hh' := g.work_bound hp.le (((div_lt_iff₀ hp).mp hl).le.trans (j.sep t hT))
    convert! div_le_div_of_nonneg_right hh' (sq_nonneg t) using 1
    · rw [div_pow]
    rw [id_eq]
    field_simp
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs,Real.sqrt_sq_eq_abs,Real.sqrt_zero] using he.sqrt

lemma work_rate (g : Forward M e D f) (hh : j.limit ≤ 0) :
    Tendsto (fun t => dilationAt M f t/t) atTop (𝓝 (j.speedScale^2)) := by
  have he := (j.inner_small g hh).add ((j.outer.inner (𝕜:=ℝ) j.velocity).const_mul (outerMass M))
  rw [zero_add,real_inner_self_eq_norm_sq,←j.squared_scale] at he
  apply he.congr'
  have hp := (j.far_velocity.eventually_const_lt (j.hc.trans_le (j.drift hh)))
  filter_upwards [j.late,hp] with t ht hr
  have hy : 0 < rho M f t := by simpa only [zero_mul] using (lt_div_iff₀ (j.pos ht)).mp hr
  have hx : Ejection.radialSpeed M f t*rho M f t =
      ⟪jacobi M f t,deriv (jacobi M f) t⟫ := div_mul_cancel₀ _ hy.ne'
  rw [g.work_split (j.pos ht).le (j.apart ht) hy,hx,real_inner_smul_left]
  ring

theorem score_growth (g : Forward M e D f) (hh : j.limit ≤ 0) :
    Tendsto (fun t => score M e f t / t) atTop
      (𝓝 (j.speedScale * (j.speedScale ^ 2 - 2*e))) := by
  have ha := j.positive_scale hh
  have hi := j.speed_ratio hh
  have hd := (j.work_rate g hh).div hi ha.ne'
  rw [sq, mul_div_cancel_right₀ _ ha.ne'] at hd
  have hs := hi.mul ((hd.pow 2).sub_const (2*e))
  apply hs.congr'
  filter_upwards [j.late] with t ht
  have hp := g.rad_pos (j.pos ht).le
  have hp' := j.pos ht
  rw [Pi.div_apply,score,←g.rad_sq hp'.le]
  field_simp

end Channel

end Tidal.LongRange

end ThreeBody.Space
