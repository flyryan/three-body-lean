module

public import ThreeBody.SpatialWaitCalibration

/-! # Both conditional probabilities with constants fixed by one physical orbit -/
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
variable (H : Curve φ) {P L e : ℝ}

/-- Excluding every input with no positive clearance changes neither
conditional fraction, at any finite horizon. -/
lemma remove (T R : ℝ) :
    volume.real (before φ T R \ H.spectrum) / volume.real (Tube.safe H R) = observed φ T R := by
  rw [same_length]
  unfold observed Measure.real
  rw [measure_sdiff_null (negligible H)]

structure Record (P L : ℝ) : Prop where
  period : 0 < P
  depth : 0 < L
  calibrated : ∃ (F : Sweep (φ H.tuned) H.tuned),
    H.Catalog H.tuned F.D F.f F.date ∧
    Tendsto (fun n => F.date (n+1)-F.date n) atTop (𝓝 P) ∧
    Tendsto (fun t => t^4 * lengthAt F.f t) (Average.minima F.f) (𝓝 L)
  counts : ∀ z > (0:ℝ), Tendsto
    (fun R => share φ ⌊z*countScale P L R⌋₊ R) (𝓝[>] 0) (𝓝 (distribution z))
  clock : ∀ z > (0:ℝ), Tendsto
    (fun R => observed φ (z*timeScale P L R) R) (𝓝[>] 0) (𝓝 (distribution z))
  safe_counts : ∀ z > (0:ℝ), Tendsto (fun R : ℝ =>
    volume.real (within φ ⌊z*countScale P L R⌋₊ R \ H.spectrum) /
      volume.real (Tube.safe H R)) (𝓝[>] 0) (𝓝 (distribution z))
  elapsed : ∀ z > (0:ℝ), Tendsto (fun R : ℝ =>
    volume.real (before φ (z*timeScale P L R) R \ H.spectrum) /
      volume.real (Tube.safe H R)) (𝓝[>] 0) (𝓝 (distribution z))

/-- The same parameters give the probability of a visit and the time
it takes to see one. They may be read on a single tuned trajectory. -/
theorem from_limits (hv : ContDiffAt ℝ 1 φ H.tuned)
    (F : Sweep (φ H.tuned) H.tuned)
    (hr : Average.Realization (φ H.tuned) H.tuned e F.D F.f L) :
    ∃ P c : ℝ, Tube.Statistics H c ∧ quadratic H*c^2 = L/P^4 ∧ Record H P L := by
  obtain ⟨P,hp,ht,g⟩ := Spacing.from_orbit H hv F hr
  have hl := hr.positive
  have he := cancel g hp hl rfl
  have h₁ := fun z (hz : 0 < z) => count_ratio g hp hl he hz
  have h₂ := fun z (hz : 0 < z) => clock_ratio g F ht hp hl he hz
  refine ⟨P,_,statistics H g,he,hp,hl,⟨F,H.catalog F,?_,hr.minimum⟩,h₁,h₂,?_,?_⟩
  · obtain ⟨l,θ,W,d,m,_⟩ := hr.formula
    obtain ⟨phase,T,C,w⟩ := m.phases
    rw [←tendsto_nhds_unique (F.period w) ht]
    exact Spacing.step (Spacing.calendar w)
  · exact fun z hz => (h₁ z hz).congr fun R => (exclude H _ R).symm
  exact fun z hz => (h₂ z hz).congr fun R => (remove H _ R).symm

end Tidal.Shooting.Slow.Wait

end ThreeBody.Space
