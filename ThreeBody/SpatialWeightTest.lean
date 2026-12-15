module

public import ThreeBody.SpatialWeightSurvival

/-! # A single time or count tests the complete probability law -/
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
variable {A B : ℝ → Set ℝ} {P L d q : ℝ}

lemma Observation.weighted (h : Observation φ A b) (g : Laws H c)
    (ht : Flat μ H.tuned a) (ha : 0 < a) (hs : Sparse H μ) :
    Tendsto (fun R => conditional μ φ (A R) R) (𝓝[>] 0) (𝓝 b) := by
  have ht' := ((hs.agree g ha.le ht).conditional g ha h.event).add h.seen
  rw [zero_add] at ht'
  exact ht'.congr fun R => sub_add_cancel _ _

/-- The limiting probability at any single positive finite scale factor
characterizes the exact criterion. -/
theorem Observation.test (h : Observation φ A b) (g : Laws H c)
    (ht : Flat μ H.tuned a) (ha : 0 < a) :
    Tendsto (fun R => conditional μ φ (A R) R) (𝓝[>] 0) (𝓝 b) ↔ Sparse H μ :=
  ⟨fun hs => (criterion g ha.le ht).mp (h.identify g ht ha hs), h.weighted g ht ha⟩

/-- Even when sampling fails the test, a single limiting fraction
determines the curve of all the other observations. -/
theorem Observation.predict (h : Observation φ A b) (h' : Observation φ B d)
    (g : Laws H c) (ht : Flat μ H.tuned a) (ha : 0 < a)
    (hs : Tendsto (fun R => conditional μ φ (B R) R) (𝓝[>] 0) (𝓝 q)) :
    Tendsto (fun R => conditional μ φ (A R) R)
      (𝓝[>] 0) (𝓝 (1-((1-b)/(1-d))*(1-q))) := by
  have hw := ((h.ratio h' g ht ha).mul (hs.const_sub 1)).const_sub 1
  refine hw.congr' ?_
  filter_upwards [h.event,h'.event,h'.positive g ht ha] with R hR hR' hm
  have he : 0 < μ.real (close φ R) := hm.trans_le (measureReal_mono sdiff_subset)
  have hh : μ.real (close φ R)-μ.real (B R) ≠ 0 := by
    rw [←measureReal_sdiff hR'.2 hR'.1]
    exact hm.ne'
  unfold pending conditional
  rw [measureReal_sdiff hR.2 hR.1,measureReal_sdiff hR'.2 hR'.1,one_sub_div he.ne']
  field_simp
  exact sub_sub_cancel _ _

theorem median_test (hr : Record H P L) (g : Laws H c) (ht : Flat μ H.tuned a) (ha : 0 < a) :
    Tendsto (fun R => conditional μ φ (byTime φ P L (3/4) R) R)
      (𝓝[>] 0) (𝓝 (1/2)) ↔ Sparse H μ := by
  rw [←checkpoints.1]
  exact (at_time hr (by norm_num : (0:ℝ) < 3/4)).test g ht ha

end Tidal.Shooting.Slow.Weight

end ThreeBody.Space
