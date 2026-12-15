module

public import ThreeBody.SpatialWaitLaw

/-! # For each physical threshold, how far ahead should one look? -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Wait
open Variation Spacing Tube MeasureTheory
open Depth (Pass)
open BoundedPair (lengthAt)
variable {k l b T s t δ ρ c a z h R ε : ℝ} {φ : ℝ → ℝ} {H : Curve φ}
/-- Inverse of the characteristic pass count for threshold R. -/
def stepSize (H : Curve φ) (c R : ℝ) := (R/(quadratic H*c^2))^((1:ℝ)/6)

lemma rescale (g : Laws H c) :
    Tendsto (stepSize H c) (𝓝[>] 0) (𝓝[>] 0) := by
  have hc := g.positive
  have hq := (quadratic_bounds H g.smooth).1
  exact root_tends (by positivity) (by norm_num)

lemma undo (g : Laws H c) (hR : 0 < R) : level H c (stepSize H c R) = R := by
  have hc := g.positive
  have hq := (quadratic_bounds H g.smooth).1
  unfold level stepSize
  rw [←Real.rpow_mul_natCast (by positivity),
    show (1:ℝ)/6*((6:ℕ):ℝ) = 1 by norm_num,Real.rpow_one,mul_div_cancel₀ _ (by positivity)]

def horizon (H : Curve φ) (c z R : ℝ) := Tube.cut z (stepSize H c R)

theorem condition (g : Laws H c) (hz : 0 < z) :
    Tendsto (fun R : ℝ => share φ (horizon H c z R) R) (𝓝[>] 0) (𝓝 (distribution z)) := by
  refine ((scaled_share g hz).comp (rescale g)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with R hr
  simp only [Function.comp_apply,undo g (show 0 < R from hr),horizon]

lemma exclude (H : Curve φ) (N : ℕ) (R : ℝ) :
    volume.real (within φ N R \ H.spectrum) / volume.real (Tube.safe H R) = share φ N R := by
  rw [same_length]
  unfold share Measure.real
  rw [measure_sdiff_null (negligible H)]

/-- The same law after removing all flights with zero clearance. -/
theorem conditional_safe (g : Laws H c) (hz : 0 < z) :
    Tendsto (fun R : ℝ => volume.real (within φ (horizon H c z R) R \ H.spectrum) /
      volume.real (Tube.safe H R)) (𝓝[>] 0) (𝓝 (distribution z)) :=
  (condition g hz).congr fun R => (exclude H _ R).symm

lemma median (g : Laws H c) :
    Tendsto (fun R : ℝ => share φ (horizon H c (3/4) R) R) (𝓝[>] 0) (𝓝 (1/2)) := by
  have hh := condition g (show (0:ℝ) < 3/4 by norm_num)
  norm_num [distribution] at hh ⊢
  exact hh

lemma double (g : Laws H c) :
    Tendsto (fun R : ℝ => share φ (horizon H c 2 R) R) (𝓝[>] 0) (𝓝 (11/12)) := by
  have hh := condition g (show (0:ℝ) < 2 by norm_num)
  norm_num [distribution] at hh ⊢
  exact hh

end Tidal.Shooting.Slow.Wait

end ThreeBody.Space
