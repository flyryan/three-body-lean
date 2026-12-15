module

public import ThreeBody.SpatialTubeRatio

/-! # How often does a finite close encounter occur under uniform launch uncertainty? -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Tube
open Variation Spacing MeasureTheory
variable {k l b T s t δ ρ c a : ℝ} {φ : ℝ → ℝ}
variable (H : Curve φ)

/-- Widths in the original velocity coordinate. The denominator in
fraction is the length 1/50 of the full admissible interval. -/
structure Statistics (c : ℝ) : Prop where
  scales : Laws H c
  width : Tendsto (fun ρ : ℝ => volume.real (tube H ρ) / ρ^((2:ℝ)/3))
    (𝓝[>] 0) (𝓝 (3*c^((1:ℝ)/3)))
  dimension : Tendsto (fun ρ : ℝ => 1-Real.log (volume.real (tube H ρ))/Real.log ρ)
    (𝓝[>] 0) (𝓝 (1/3))
  null : volume H.spectrum = 0
  equal : ∀ R, volume.real (safe H R) = volume.real (close φ R)
  positive : ∀ R > (0:ℝ), 0 < volume.real (safe H R)
  measurable : ∀ R ≤ (1:ℝ), MeasurableSet (safe H R) ∧ MeasurableSet (close φ R)
  physical : Tendsto (fun R : ℝ => fraction φ R / R^((1:ℝ)/3))
    (𝓝[>] 0) (𝓝 (150*(c/quadratic H)^((1:ℝ)/3)))
  rescale : ∀ a > (0:ℝ), Tendsto
    (fun R : ℝ => volume.real (safe H (a^3*R))/volume.real (safe H R))
    (𝓝[>] 0) (𝓝 a)
  halve : Tendsto (fun R : ℝ => volume.real (safe H (R/8))/volume.real (safe H R))
    (𝓝[>] 0) (𝓝 (1/2))

theorem statistics (g : Laws H c) : Statistics H c :=
  ⟨g,content g,minkowski_dimension g,negligible H,same_length H,visits H,
    fun _ h => ⟨measurable_safe H h,measurable_close H h⟩,
    proportion g,fun _ ha => ratio g ha,eighth g⟩

theorem general (hv : ContDiffAt ℝ 1 φ H.tuned) : ∃ c, Statistics H c := by
  obtain ⟨c,g⟩ := exists_constant H hv
  exact ⟨c,statistics H g⟩

theorem fixed_speed {p : ℝ} (hp : 1 ≤ p) : ∃ c, Statistics (Curve.constant hp) c :=
  general _ contDiffAt_const

theorem fixed_energy {e : ℝ} (he : -(2/3) ≤ e) : ∃ c, Statistics (Curve.level he) c :=
  general _ (energy_rule he (Curve.level he).aims.small)

end Tidal.Shooting.Slow.Tube

end ThreeBody.Space
