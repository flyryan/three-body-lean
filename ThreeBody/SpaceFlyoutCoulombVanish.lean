module

public import ThreeBody.SpaceFlyoutCoulombMean

/-! # Vanishing of the oscillatory coefficient at every late physical minimum -/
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

lemma waveform (t : ℝ) :
    Average.primitive Average.centered t =
    -(sin (anomaly t))*profile t*((7-2*cos (anomaly t))/6) := by
  rw [Average.square_integral,Average.wave,profile]
  linear_combination (sin (anomaly t)/3) * Real.sin_sq_add_cos_sq (anomaly t)

lemma wave_profile (t : ℝ) :
    |Average.primitive Average.centered t| ≤ 2*profile t := by
  rw [waveform,abs_mul,abs_mul,abs_neg,abs_of_nonneg (RadialPhase.profile_nonnegative t)]
  have hc := abs_le.mp (abs_cos_le_one (anomaly t))
  have hs : |(7-2*cos (anomaly t))/6| ≤ 2 := abs_le.mpr (by constructor <;> linarith)
  rw [mul_comm 2 (profile t)]
  exact mul_le_mul (mul_le_of_le_one_left (RadialPhase.profile_nonnegative t)
    (abs_sin_le_one _)) hs (abs_nonneg _) (RadialPhase.profile_nonnegative t)

lemma profile_zero (hl : l ≤ atTop) (hr : Tendsto (lengthAt f) l (𝓝 0)) (ha : 0 < a) (hd : ‖d‖ = 1)
    (hx : RadialPhase.Close (fun t => pair (f t))
      (fun t => (a*profile (ν*t+θ)) • d)) :
    Tendsto (fun t => profile (ν*t+θ)) l (𝓝 0) := by
  have hp : Tendsto (fun t => pair (f t)) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hr
  have hz := (hp.sub (hx.limit.mono_left hl)).norm.div_const a
  rw [sub_zero,norm_zero,zero_div] at hz
  apply hz.congr'
  filter_upwards with t
  rw [sub_sub_cancel,norm_smul,hd,mul_one,Real.norm_of_nonneg
    (mul_nonneg ha.le (RadialPhase.profile_nonnegative _)),mul_div_cancel_left₀ _ ha.ne']

lemma spin_at_zero (hl : l ≤ atTop) (hr : Tendsto (lengthAt f) l (𝓝 0)) (W B : E) (ha : 0 < a) (hd : ‖d‖ = 1)
    (hx : RadialPhase.Close (fun t => pair (f t))
      (fun t => (a*profile (ν*t+θ)) • d)) :
    Tendsto (periodicSpin M a ν θ W B d) l (𝓝 (driftSpin M a W B d)) := by
  have hh := (profile_zero hl hr ha hd hx).const_mul 2
  rw [mul_zero] at hh
  have he : Tendsto (fun t => Average.primitive Average.centered (ν*t+θ))
      l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hh
    filter_upwards with t
    rw [Real.norm_eq_abs]
    exact wave_profile _
  simpa only [mul_zero,zero_smul,zero_add] using!
    ((he.const_mul (a^2/ν)).smul_const (leading M W d)).add_const (driftSpin M a W B d)

end Tidal.LongRange

end ThreeBody.Space
