module

public import ThreeBody.SpaceFlyoutCoulombOrbit

/-! # Transferring a spin expansion to the actual minima of separation -/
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
open Average (minima_top at_minima)

variable {k ψ : ℝ → ℝ} {l : Filter ℝ}

lemma spin_variation (hc : Tendsto (fun t => (ψ t)^2 • J t) l (𝓝 C))
    (hd : Tendsto (fun t => k t • ((ψ t)^2 • J t-C)) l (𝓝 B)) :
    Tendsto (fun t => k t*((ψ t)^4 * ‖J t‖^2 - ‖C‖^2)) l (𝓝 (2*⟪B,C⟫)) := by
  have h := hd.inner (𝕜:=ℝ) (hc.add_const C)
  rw [inner_add_right,←two_mul] at h
  apply h.congr'
  filter_upwards with t
  rw [real_inner_smul_left,inner_sub_left,inner_add_right,inner_add_right,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm C,
    norm_smul_of_nonneg (sq_nonneg _)]
  ring

lemma separation_limit (g : Clock M f) (hs : Tendsto ψ (minima f) atTop)
    (hc : Tendsto (fun t => (ψ t)^2 • BoundedPair.turn f t) (minima f) (𝓝 C)) :
    Tendsto (fun t => (ψ t)^4 * lengthAt f t) (minima f) (𝓝 (‖C‖^2/(2*gm M))) := by
  have hp := mul_pos two_pos (gm_pos M)
  have he := Average.denominator g
  apply ((hc.norm.pow 2).div he hp.ne').congr'
  filter_upwards [g.closest.filter_mono minima_top,at_minima,
    he.eventually (lt_mem_nhds hp),hs.eventually (eventually_gt_atTop (0:ℝ))]
    with t ht hm hv _
  rw [Pi.div_apply,div_eq_iff hv.ne',norm_smul_of_nonneg (sq_nonneg _),mul_pow,
    (ht hm).2.2]
  ring

theorem separation_correction (g : Clock M f) (hs : Tendsto ψ (minima f) atTop)
    (hk : Tendsto (fun t => k t/(ψ t)^4) (minima f) (𝓝 0))
    (hc : Tendsto (fun t => (ψ t)^2 • BoundedPair.turn f t) (minima f) (𝓝 C))
    (hd : Tendsto (fun t => k t • ((ψ t)^2 • BoundedPair.turn f t-C))
      (minima f) (𝓝 B)) :
    Tendsto (fun t => k t*((ψ t)^4 * lengthAt f t - ‖C‖^2/(2*gm M)))
      (minima f) (𝓝 (⟪B,C⟫/gm M)) := by
  have hr := separation_limit g hs hc
  have he := (Average.energy_limit g).mono_left (minima_top (f:=f))
  have hv := ((hk.mul (hr.pow 2)).mul he).const_mul 2
  have hi := ((spin_variation hc hd).sub hv).div_const (2*gm M)
  have hp := gm_pos M
  rw [zero_mul,zero_mul,mul_zero,sub_zero,mul_div_mul_left _ _ two_ne_zero] at hi
  apply hi.congr'
  filter_upwards [g.closest.filter_mono minima_top,at_minima,
    hs.eventually (eventually_gt_atTop (0:ℝ))] with t ht hm hu
  rw [(ht hm).2.2]
  field_simp
  ring

end Tidal.LongRange

end ThreeBody.Space
