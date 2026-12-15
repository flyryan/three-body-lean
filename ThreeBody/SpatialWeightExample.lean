module

public import ThreeBody.SpatialWeightDoubling

/-! # A fair mixture of two continuous random draws -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Weight
open Variation Spacing Tube Wait MeasureTheory
variable {k l b T s t δ ρ c a z h R ε C : ℝ} {φ w : ℝ → ℝ} {H : Curve φ} {E U : Set ℝ}
variable {μ : Measure ℝ} [IsFiniteMeasure μ]
/-- Half a uniform draw on the launch interval. For the other half draw
u uniformly from [0,1/50] and return the first collision velocity plus u². -/
def source := Icc (0:ℝ) (1/50)
def adjust (H : Curve φ) (u : ℝ) := H.contact 0 + u^2
def mixture (H : Curve φ) : Measure ℝ :=
  ENNReal.ofReal 25 • (volume.restrict interval + (volume.restrict source).map (adjust H))

lemma measurable_adjust (H : Curve φ) : Measurable (adjust H) :=
  (continuous_const.add (continuous_id.pow 2)).measurable

lemma legal (H : Curve φ) {u : ℝ} (hu : u ∈ source) : adjust H u ∈ interval := by
  have hb := pow_le_pow_left₀ hu.1 hu.2 2
  have hh := abs_le.mp (H.tight 0)
  unfold adjust
  exact ⟨by linarith [sq_nonneg u],by linarith⟩

lemma mixture_value (H : Curve φ) (he : MeasurableSet E) :
    mixture H E = ENNReal.ofReal 25 *
      (volume (E ∩ interval) + volume (adjust H ⁻¹' E ∩ source)) := by
  rw [mixture,smul_apply,add_apply,Measure.restrict_apply he,
    Measure.map_apply (measurable_adjust H) he,
    Measure.restrict_apply ((measurable_adjust H) he)]
  rfl

lemma mixture_real (H : Curve φ) (he : MeasurableSet E) :
    (mixture H).real E =
      25*(volume.real (E ∩ interval) + volume.real (adjust H ⁻¹' E ∩ source)) := by
  have h₁ : volume (E ∩ interval) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono inter_subset_right)
  have h₂ : volume (adjust H ⁻¹' E ∩ source) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono inter_subset_right)
  unfold Measure.real
  rw [mixture_value H he,ENNReal.toReal_mul,ENNReal.toReal_add h₁ h₂,
    ENNReal.toReal_ofReal (by norm_num)]

theorem mixture_prob (H : Curve φ) : IsProbabilityMeasure (mixture H) := by
  constructor
  rw [mixture_value H MeasurableSet.univ,preimage_univ,univ_inter,univ_inter,
    interval,source,Real.volume_Icc,Real.volume_Icc,←ENNReal.ofReal_add (by norm_num)
      (by norm_num),←ENNReal.ofReal_mul (by norm_num)]
  norm_num

end Tidal.Shooting.Slow.Weight

end ThreeBody.Space
