module

public import ThreeBody.SpaceFlyoutCoulombOrbitContinuity

/-! # The limiting eccentricity vector extends across any late pair impact -/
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
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace BinaryEnd
open Detection (rho innerRadius outerRadius positive_gravity)
open Scattering (Tracks Decay limited fixed integrate)
open RadialPhase (instant pairing lenz central)
variable {P₁ Z₁ : Triple3} {k l δ ε η h₀ ω θ₀ : ℝ} {p q p₀ q₀ α β : ℝ → ℝ}
  {R S J₁ F G F₁ G₁ : ℝ → E}
open RadialPhase (lenz_regular vector_ray lenz_rate)

namespace Regular
variable (j : Regular M e D f t)
include j

lemma limit (hz : pair (f t) = 0) :
    Tendsto (fun s => unitEdge (pair (f s))) (𝓝[≠] t) (𝓝 (-lenz M f t)) := by
  obtain ⟨_,a,_,hv⟩ := j.law.second (sub_eq_zero.mp hz).symm
  have h : Tendsto (fun s => unitEdge (pair (f s))) (𝓝[≠] t) (𝓝 a) := hv
  rw [lenz,ite_eq_left hz,h.limUnder_eq,neg_neg]
  exact h

lemma velocity_bound (hz : lengthAt f t = 0) :
    ∀ᶠ s in 𝓝[≠] t, |s-t| * ‖pair (deriv f s)‖ ≤ 2*gm M := by
  filter_upwards [j.fast hz,mem_nhdsWithin_of_mem_nhds j.near] with s hs hs'
  apply (mul_le_mul_of_nonneg_right (hs.trans (abs_real_inner_le_norm _ _)) (norm_nonneg _)).trans
  rw [mul_assoc,←sq]
  exact hs'.speed

lemma lenz_small (hz : pair (f t) = 0) :
    Tendsto (fun s => lenz M f s + unitEdge (pair (f s))) (𝓝[≠] t) (𝓝 0) := by
  let K := 2*gm M
  have h₀ : lengthAt f t = 0 := norm_eq_zero.mpr hz
  have h := BoundedPair.turn_rate j.flow j.here j.far
  have hm : moment (pair (f t)) (Bounds.field M (f t)) = 0 :=
    norm_le_zero_iff.mp ((moment_le _ _).trans (by rw [hz,norm_zero,zero_mul]))
  rw [hm] at h
  refine squeeze_zero_norm'
    (a:=fun s => ‖_root_.slope (BoundedPair.turn f) t s‖*K/gm M) ?_ ?_
  · filter_upwards [velocity_bound j h₀, j.law.isolated,
      self_mem_nhdsWithin] with s hs ho hn
    have hp : 0 < |s-t| := abs_pos.mpr (sub_ne_zero.mpr (show s ≠ t from hn))
    rw [lenz_regular M ho,vector_ray (gm_pos M),slope_def_module,BoundedPair.turn_zero h₀,
      sub_zero,norm_smul,norm_inv,Real.norm_eq_abs]
    apply div_le_div_of_nonneg_right _ (gm_pos M).le
    rw [mul_assoc,←div_eq_inv_mul,le_div_iff₀ hp]
    change ‖pair (deriv f s)‖*‖BoundedPair.turn f s‖*|s-t| ≤ ‖BoundedPair.turn f s‖*K
    linarith only [mul_le_mul_of_nonneg_left hs (norm_nonneg (BoundedPair.turn f s))]
  simpa only [norm_zero,zero_mul,zero_div] using (h.tendsto_slope.norm.mul_const K).div_const (gm M)

lemma lenz_cont : ContinuousAt (lenz M f) t := by
  by_cases hz : pair (f t) = 0
  · have h := (j.lenz_small hz).sub (j.limit hz)
    rw [continuousAt_iff_punctured_nhds]
    simpa only [add_sub_cancel_right,zero_sub,neg_neg] using h
  exact (lenz_rate j.law
    (Ejection.outside_regular j.far (norm_pos_iff.mpr hz))).continuousAt

end Regular

end BinaryEnd

end Tidal.LongRange

end ThreeBody.Space
