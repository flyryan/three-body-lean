module

public import ThreeBody.SpaceFlyoutCoulombHarmonic

/-! # At periapses the order-four oscillatory term disappears -/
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
open RadialPhase (mean mean_rate anomaly anomaly_mean mean_anomaly profile profile_cont)
variable {ν : ℝ}

variable {l : Filter ℝ}

lemma third_profile {x : ℝ → ℝ} (h : Tendsto (fun t => profile (x t)) l (𝓝 0)) :
    Tendsto (fun t => Average.primitive cube (x t)) l (𝓝 0) := by
  have hc : Tendsto (fun t => cos (anomaly (x t))) l (𝓝 1) := by
    simpa only [profile,sub_zero,sub_sub_cancel] using h.const_sub 1
  have hs : Tendsto (fun t => sin (anomaly (x t))^2) l (𝓝 0) := by
    simpa only [Real.sin_sq,one_pow,sub_self] using! (hc.pow 2).const_sub 1
  have hv : Tendsto (fun t => sin (anomaly (x t))) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.sqrt_sq_eq_abs,Real.norm_eq_abs,Real.sqrt_zero] using hs.sqrt
  have ha := hv.mul ((((hc.const_mul (27/8)).const_add (-55/24)).sub
      ((hc.pow 2).const_mul (4/3))).add ((hc.pow 3).const_mul (1/4)))
  simpa only [cube_integral,swing,zero_mul] using! ha

variable (g : Frame M f)

lemma Frame.swell_zero (hl : l ≤ atTop) (hr : Tendsto (lengthAt f) l (𝓝 0)) :
    Tendsto (swell g) l (𝓝 (fourth g)) := by
  have hp := profile_zero (ν:=g.periodRate) (θ:=g.angle) hl hr g.axis_pos g.unit g.ray.close
  have hh := hp.const_mul 2
  rw [mul_zero] at hh
  have he : Tendsto (fun t => Average.primitive Average.centered (g.periodRate*t+g.angle))
      l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hh
    filter_upwards with t
    rw [Real.norm_eq_abs]
    exact wave_profile _
  have h₁ := (he.const_mul (g.axis^2/g.periodRate)).const_mul (drop g)
  have h₂ := (third_profile hp).const_mul (bias M*g.axis^3/g.periodRate)
  simpa only [mul_zero,zero_add,zero_smul] using!
    ((h₁.add h₂).smul_const (mainArm g)).add_const (fourth g)

theorem Frame.spin_fourth (ho : ⟪g.W,g.d⟫ = 0)
    (hz : projected M g.axis g.B g.d = 0)
    (hl : l ≤ atTop) (hr : Tendsto (lengthAt f) l (𝓝 0)) :
    Tendsto (fun t => t^4 • BoundedPair.turn f t) l (𝓝 (fourth g)) := by
  have hh := ((g.spin_refined ho hz).mono_left hl).add (g.swell_zero hl hr)
  rw [zero_add] at hh
  have hh' := (((clock_ratio M g.W).mono_left hl).pow 4).smul hh
  rw [one_pow,one_smul] at hh'
  apply hh'.congr'
  filter_upwards [(g.top.mono_left hl).eventually (eventually_gt_atTop (0:ℝ))] with t ht
  unfold Frame.u at ht ⊢
  rw [sub_add_cancel,smul_smul,div_pow,div_mul_cancel₀ _ (pow_pos ht _).ne']

end Tidal.LongRange

end ThreeBody.Space
