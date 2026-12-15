module

public import ThreeBody.SpaceFlyoutCoulombFloor

/-! # The universal logarithmic correction to the inverse fourth-power law -/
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
lemma small_log :
    Tendsto (fun t : ℝ => (t/log t)/t^4) atTop (𝓝 0) := by
  have hl := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0))).div_atTop
    Real.tendsto_log_atTop
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [Function.comp_def,div_eq_mul_inv]
  field_simp

def Corrected (M : Masses) (f : ℝ → Triple3) (W C : E) : Prop :=
  let D₀ := ‖C‖^2/(2*gm M)
  (minima f).NeBot ∧
    Tendsto (fun t => (t/log t)*(t^4 * lengthAt f t-D₀))
      (minima f) (𝓝 (-4*shift M W*D₀)) ∧
    liminf (fun t => (t/log t)*(t^4 * lengthAt f t-D₀)) atTop =
      -4*shift M W*D₀

lemma Second.depth (g : Clock M f) (h : Second M W 0 C (BoundedPair.turn f) Z) :
    Corrected M f W C := by
  have hc := h.first
  have hd := h.logarithm
  simp only [sub_zero] at hc hd
  have hp : ∀ᶠ t : ℝ in atTop, 0 ≤ t/log t := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
    exact div_nonneg (zero_lt_one.trans ht).le (Real.log_pos ht).le
  have he := envelope g (ψ:=fun t => t) tendsto_id hp small_log hc hd
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,
    show -2*shift M W*‖C‖^2/gm M =
      -4*shift M W*(‖C‖^2/(2*gm M)) by ring] at he
  exact ⟨Average.late_minima g,he⟩

open RadialPhase (Close repeat_line)

theorem radial_second (H : Ejection.Journey M e D f) (h : Outcome D f)
    (hz : Tendsto (BoundedPair.turn f) atTop (𝓝 0)) (hw : 0 < ‖W‖)
    (hW : Tendsto (deriv (jacobi M f)) atTop (𝓝 W))
    (hl : 0 < ℓ) (hx : Close (fun t => pair (f t))
      (fun t => RadialPhase.radial (gm M) ℓ θ t • d)) :
    ∃ B Z, Offset M f W B ∧ Continuous Z ∧
      Function.Periodic Z (2*π/(ℓ^3/gm M)) ∧
      Second M W 0 (coefficient M (gm M/ℓ^2) W d) (BoundedPair.turn f) Z := by
  have hr := repeat_line (gm_pos M) hl hx
  obtain ⟨B,hB,_⟩ := offset H.toFlight h hr hw hW
  have hs := Average.singular H.toFlight h hz hw
    (RadialPhase.limiting_ray ((motion H.toFlight h).mono fun _ ht => ht.1) hW) hl hx
  obtain ⟨hc,hp,he⟩ := orbit H.toFlight h hr (match_close hx) hw hB hz
    (div_pos (mul_pos two_pos Real.pi_pos) (div_pos (pow_pos hl _) (gm_pos M)))
    (fun t => by rw [RadialPhase.radial_periodic _ (gm_pos M) hl t])
  have hi := he.first
  simp only [sub_zero] at hi
  rw [←tendsto_nhds_unique hi hs]
  exact ⟨B,_,hB,hc,hp,he⟩

/-- No angle exclusion. The logarithmic coefficient is strictly negative
when the limiting inner line is oblique to the departure velocity. -/
theorem logarithmic (H : Ejection.Journey M e D f) (h : Outcome D f)
    (hz : Tendsto (BoundedPair.turn f) atTop (𝓝 0)) (hw : 0 < ‖W‖)
    (hW : Tendsto (deriv (jacobi M f)) atTop (𝓝 W))
    (hl : 0 < ℓ) (hx : Close (fun t => pair (f t))
      (fun t => RadialPhase.radial (gm M) ℓ θ t • d)) :
    Corrected M f W (coefficient M (gm M/ℓ^2) W d) := by
  obtain ⟨g,_⟩ := RadialPhase.make_clock H h hz
  obtain ⟨_,_,_,_,_,he⟩ := radial_second H h hz hw hW hl hx
  exact he.depth g

end Tidal.LongRange

end ThreeBody.Space
