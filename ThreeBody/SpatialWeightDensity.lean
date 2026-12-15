module

public import ThreeBody.SpatialWeightRegular

/-! # Ordinary continuous probability densities on the launch interval -/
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
def interval : Set ℝ := Icc (-(1/100:ℝ)) (1/100)

def draw (w : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict interval).withDensity (fun k => ENNReal.ofReal (w k))

structure Density (w : ℝ → ℝ) : Prop where
  cont : ContinuousOn w interval
  nonneg : ∀ k ∈ interval, 0 ≤ w k
  unit : (∫ k in interval, w k) = 1

lemma Density.positive (hw : Density w) (hme : MeasurableSet E) (hE : E ⊆ interval) :
    0 ≤ᵐ[volume.restrict E] w := by
  filter_upwards [ae_restrict_mem hme] with k hk
  exact hw.nonneg k (hE hk)

theorem Density.probability (hw : Density w) : IsProbabilityMeasure (draw w) := by
  have hi : IntegrableOn w interval := hw.cont.integrableOn_Icc
  constructor
  unfold draw
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal hi (hw.positive measurableSet_Icc Subset.rfl),
    hw.unit,ENNReal.ofReal_one]

theorem Density.local_density (hw : Density w) (hk : |k| < 1/100) :
    LocalDensity (draw w) k w := by
  have hn : interval ∈ 𝓝 k := Icc_mem_nhds (abs_lt.mp hk).1 (abs_lt.mp hk).2
  have hi : IntegrableOn w interval := hw.cont.integrableOn_Icc
  refine ⟨hw.cont.continuousAt hn,interval,hn,hi,?_⟩
  intro E hE hm
  unfold draw Measure.real
  rw [withDensity_apply _ hm,Measure.restrict_restrict hm,inter_eq_left.mpr hE,
    integral_eq_lintegral_of_nonneg_ae (hw.positive hm hE) (hi.mono_set hE).aestronglyMeasurable]

theorem Density.sparse (hw : Density w) (H : Curve φ) : Sparse H (draw w) := by
  intro n
  have hk : |H.contact n| < 1/100 := lt_of_le_of_lt (H.tight n) (by norm_num)
  exact (hw.local_density hk).flat.light

theorem Density.agree (hw : Density w) (g : Laws H c) :
    Agreement φ (draw w) (w H.tuned) := by
  let _ := hw.probability
  exact (hw.sparse H).agree g (hw.nonneg _ (abs_le.mp H.result.1))
    (hw.local_density H.aims.small).flat

end Tidal.Shooting.Slow.Weight

end ThreeBody.Space
