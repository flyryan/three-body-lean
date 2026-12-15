module

public import ThreeBody.SpatialWaitRecord

/-! # A physical clock for the first close encounter -/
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
variable (H : Curve φ)

/-- A single law, with both calibration parameters tied to the actual
motion. -/
def Forecast : Prop :=
  ∃ P L c : ℝ, Tube.Statistics H c ∧ quadratic H*c^2 = L/P^4 ∧ Record H P L

theorem forecast (hv : ContDiffAt ℝ 1 φ H.tuned) : Forecast H := by
  obtain ⟨F⟩ := H.pull H.result.1
  obtain ⟨L,hr⟩ := Average.realize (H.chosen F)
  obtain ⟨P,c,hr'⟩ := from_limits H hv F hr
  exact ⟨P,L,c,hr'⟩

theorem fixed_speed {p : ℝ} (hp : 1 ≤ p) : Forecast (Curve.constant hp) :=
  forecast _ contDiffAt_const

theorem fixed_energy {e : ℝ} (he : -(2/3) ≤ e) : Forecast (Curve.level he) :=
  forecast _ (energy_rule he (Curve.level he).aims.small)

lemma checkpoints : distribution (3/4) = 1/2 ∧ distribution 1 = 2/3 ∧
    distribution 2 = 11/12 ∧ distribution 10 = 299/300 := by
  norm_num [distribution]

/-- Among launches that ever reach a distance below R, half do so
by three quarters of the characteristic time in the small-R limit. -/
theorem median_time {P L : ℝ} (hr : Record H P L) :
    Tendsto (fun R => observed φ (3/4*timeScale P L R) R) (𝓝[>] 0) (𝓝 (1/2)) := by
  rw [←checkpoints.1]
  exact hr.clock _ (by norm_num)

end Tidal.Shooting.Slow.Wait

end ThreeBody.Space
