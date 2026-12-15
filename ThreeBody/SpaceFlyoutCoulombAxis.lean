module

public import ThreeBody.SpaceFlyoutCoulombCoupling

/-! # Transfer from the eccentricity vector to the actual radial axis -/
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
open RadialPhase (lenz reaction response Leg Close instant)
open Scattering (Decay Tracks)
open Flyout (left right)
open Average (secant)
variable {l : Filter ℝ} {k : ℝ}

variable (g : Frame M f)

lemma Frame.spin_small (ho : ⟪g.W,g.d⟫ = 0) :
    Tendsto (fun t => g.u t^2 • BoundedPair.turn f t) atTop (𝓝 0) := by
  apply change_power (b:=fun t => t) 2 tendsto_id (epoch_ratio M g.W)
  have hs := Average.from_clock g.toClock g.speed g.outer g.unit g.follows
  rw [(disappears M g.axis (fun h => h.1 ho)).2] at hs
  exact hs

lemma Frame.element_small (ho : ⟪g.W,g.d⟫ = 0) :
    Tendsto (fun t => g.u t^2 • (lenz M f t+g.d)) atTop (𝓝 0) := by
  apply change_power (b:=fun t => t) 2 tendsto_id (epoch_ratio M g.W)
  apply tail_zero (n:=2) (Y:=response M f) (by decide) g.deviation
  · filter_upwards [eventually_gt_atTop g.T] with t ht
    exact (g.vector_deriv ht).add_const _
  exact change_power (a:=fun t => t) (b:=g.u) 3 g.top (clock_ratio M g.W) (g.weakens ho)

lemma Frame.frame_error (ho : ⟪g.W,g.d⟫ = 0) :
    Tendsto (fun t => g.u t^2 • (pair (f t) + lengthAt f t • lenz M f t))
      atTop (𝓝 0) := by
  have hv := (g.spin_small ho).norm
  rw [norm_zero] at hv
  have hh := (mul_vanish hv g.pairs).div_const (gm M)
  rw [zero_div] at hh
  refine squeeze_zero_norm' ?_ hh
  filter_upwards [g.late] with t ht
  rw [norm_smul_of_nonneg (sq_nonneg _),g.vector_dist ht,norm_smul_of_nonneg (sq_nonneg _)]
  exact le_of_eq (by ring)

theorem Frame.axis_error (ho : ⟪g.W,g.d⟫ = 0) :
    Tendsto (fun t => g.u t^2 • (pair (f t)-lengthAt f t • g.d)) atTop (𝓝 0) := by
  have hh : Tendsto (fun t => g.u t^2 • lengthAt f t • (lenz M f t+g.d))
      atTop (𝓝 0) := by
    have he := (g.element_small ho).norm
    rw [norm_zero] at he
    have hv := mul_vanish he g.distances
    refine squeeze_zero_norm' ?_ hv
    filter_upwards with t
    rw [smul_comm,norm_smul,Real.norm_of_nonneg (show 0 ≤ lengthAt f t from norm_nonneg _),
      mul_comm]
  have h := (g.frame_error ho).sub hh
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards with t
  module

lemma Frame.matching :
    Tendsto (fun t => g.u t • (pair (f t)-g.model t • g.d)) atTop (𝓝 0) := by
  have he := (epoch_ratio M g.W).smul (match_close g.ray.close)
  rw [smul_zero] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [smul_smul,div_mul_cancel₀ _ ht.ne']
  rfl

lemma Frame.radius_match :
    Tendsto (fun t => g.u t*(lengthAt f t-g.model t)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.mp g.matching)
  filter_upwards with t
  have hp : 0 ≤ g.model t := mul_nonneg (by
    have := gm_pos M
    exact div_nonneg this.le (sq_nonneg _)) (RadialPhase.profile_nonnegative _)
  have hh := abs_norm_sub_norm_le (pair (f t)) (g.model t • g.d)
  rw [norm_smul_of_nonneg hp,g.unit,mul_one] at hh
  rw [norm_smul,norm_mul,Real.norm_eq_abs (lengthAt f t-g.model t)]
  exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)

end Tidal.LongRange

end ThreeBody.Space
