module

public import ThreeBody.SpatialSpacingRadial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # A bound on phase error that does not grow quadratically in time -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Spacing
open Variation
variable {k l b T s t δ : ℝ}
open Burrau (moment)
open Tilt (mass axis base normal)
open RadialPhase (reaction)
variable {p q r a : ℝ} {φ : ℝ → ℝ}

variable {F : Sweep p k} {G : Sweep q l}

lemma amp (F : Sweep p k) (hs : 0 ≤ s) : 3/4 ≤ F.amplitudeAt s := by
  have hp := F.amp_pos hs
  have hh := F.amplitude hs
  have he : F.amplitudeAt s ^ 2 = F.power s := F.amp_squared hs
  nlinarith only [hp,he,hh.1]

lemma wedge (F : Sweep p k) (G : Sweep q l) (hs : 0 ≤ s) :
    F.amplitudeAt s * G.amplitudeAt s * sin (F.angle s - G.angle s) =
      (F.line s-G.line s)*G.radial s - (F.radial s-G.radial s)*G.line s := by
  rw [Real.sin_sub,(F.identity hs).1,(F.identity hs).2,(G.identity hs).1,(G.identity hs).2]
  ring

lemma phase_error (K : Sweep.Matched F G b δ) (hs : 0 ≤ s) :
    |sin (F.angle s - G.angle s)| ≤ runway b s*δ := by
  have h₁ := (K.change hs).rise
  rw [Real.norm_eq_abs] at h₁
  have h₂ : |G.radial s| ≤ 11/10 := G.trial.radial (G.ray.nonneg hs)
  have h₃ := mul_le_mul h₁ h₂ (abs_nonneg _) (by have := (K.near hs).amplitude; positivity)
  have h₄ := mul_le_mul (radial_change K hs) (G.line_band hs) (abs_nonneg _)
    (by have := (K.near hs).amplitude; positivity)
  rw [←abs_mul] at h₃ h₄
  have h₅ := (abs_sub _ _).trans (add_le_add h₃ h₄)
  rw [←wedge F G hs,abs_mul,abs_of_pos (mul_pos (F.amp_pos hs) (G.amp_pos hs))] at h₅
  have h₆ := mul_le_mul_of_nonneg_right
    (mul_le_mul (amp F hs) (amp G hs) (by norm_num) (F.amp_pos hs).le)
    (abs_nonneg (sin (F.angle s-G.angle s)))
  unfold scale at h₅
  linarith only [h₅,h₆,abs_nonneg (sin (F.angle s-G.angle s))]

end Tidal.Shooting.Slow.Spacing

end ThreeBody.Space
