module

public import ThreeBody.SpaceFlyoutCoulombRadial

/-! # Cancellation of the radial second-order remainder -/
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

lemma periodicSpin_rate (M : Masses) (a θ t : ℝ) (W B d : E) (hν : 0 < ν) :
    HasDerivAt (periodicSpin M a ν θ W B d)
      (leading M W ((a*profile (ν*t+θ)) • d) + (2:ℝ) • coefficient M a W d) t := by
  have hd := ((Average.oscillation_rate a θ t hν).smul_const (leading M W d)).add_const
    (driftSpin M a W B d)
  convert! hd using 1
  rw [Average.quadratic,Average.coefficient_eq]
  module

lemma split_profile (M : Masses) (a ν θ t : ℝ) (W B d : E) :
    tilted M W B ((a*profile (ν*t+θ)) • d) +
      (2*shift M W) • coefficient M a W d +
      (3:ℝ) • periodicSpin M a ν θ W B d t =
    (a^2 * Average.centered (ν*t+θ)) • tangent M W B d +
      (bias M*a^3 * cube (ν*t+θ)) • tangent M W d d +
      (3 * Average.oscillation a ν θ t) • leading M W d := by
  rw [tilted_radial,periodicSpin,driftSpin,cube,Average.centered]
  module

lemma radial_adjustment (M : Masses) (a θ : ℝ) (W B d : E) (hν : 0 < ν) :
    ∃ Y, Adjusted (shift M W) (coefficient M a W d)
      (fun t => leading M W ((a*profile (ν*t+θ)) • d))
      (fun t => tilted M W B ((a*profile (ν*t+θ)) • d))
      (periodicSpin M a ν θ W B d) Y := by
  obtain ⟨Y,hy,hd⟩ := corrections hν a (bias M) θ
    (tangent M W B d) (tangent M W d d) (leading M W d)
  refine ⟨Y,periodicSpin_bdd _ _ _ _ _ _ _,hy,
    fun t => periodicSpin_rate M a θ t W B d hν,?_⟩
  intro t
  rw [split_profile]
  exact hd t

open RadialPhase (Close repeat_line)

theorem radial_formula (H : Flight M e D f) (h : Outcome D f)
    (hz : Tendsto (BoundedPair.turn f) atTop (𝓝 0)) (hw : 0 < ‖W‖)
    (hB : Offset M f W B) (hl : 0 < ℓ) (hx : Close (fun t => pair (f t))
      (fun t => RadialPhase.radial (gm M) ℓ θ t • d)) :
    Second M W 0 (coefficient M (gm M/ℓ^2) W d) (BoundedPair.turn f)
      (periodicSpin M (gm M/ℓ^2) (ℓ^3/gm M) θ W B d) := by
  obtain ⟨Y,hY⟩ := radial_adjustment M (gm M/ℓ^2) θ W B d
    (div_pos (pow_pos hl 3) (gm_pos M))
  exact integrated hY hz (Average.regular_tail H h)
    (expansion H h (repeat_line (gm_pos M) hl hx) (match_close hx) hw hB)

end Tidal.LongRange

end ThreeBody.Space
