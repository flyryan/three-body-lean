module

public import ThreeBody.SpatialWeightLate

/-! # Universal ratios of late first visits, even for singular laws -/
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
variable {A B : ℝ → Set ℝ} {d : ℝ}

omit [IsFiniteMeasure μ] in
theorem Observation.ratio (h : Observation φ A b) (h' : Observation φ B d) (g : Laws H c)
    (ht : Flat μ H.tuned a) (ha : 0 < a) :
    Tendsto (fun R => μ.real (pending φ A R)/μ.real (pending φ B R))
      (𝓝[>] 0) (𝓝 ((1-b)/(1-d))) := by
  have hb := sub_pos.mpr h'.unfinished
  have hc := constant_pos g
  have hs := (h.tail g ht).div (h'.tail g ht) (by positivity)
  rw [mul_div_mul_left _ _ ha.ne',mul_div_mul_right _ _ hc.ne'] at hs
  refine hs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with R hr
  have hr' : 0 < R := hr
  rw [Pi.div_apply,div_div_div_cancel_right₀ (show R^((1:ℝ)/3) ≠ 0 by positivity)]

omit [IsFiniteMeasure μ] in
lemma Observation.positive (h : Observation φ A b) (g : Laws H c)
    (ht : Flat μ H.tuned a) (ha : 0 < a) :
    ∀ᶠ R : ℝ in 𝓝[>] 0, 0 < μ.real (pending φ A R) := by
  have hb := sub_pos.mpr h.unfinished
  have hc := constant_pos g
  have hs := (h.tail g ht).eventually (lt_mem_nhds (by positivity))
  filter_upwards [hs,self_mem_nhdsWithin] with R h hp
  have hr' : 0 < R := hp
  rwa [lt_div_iff₀ (show 0 < R^((1:ℝ)/3) by positivity),zero_mul] at h

lemma Observation.identify (h : Observation φ A b) (g : Laws H c)
    (ht : Flat μ H.tuned a) (ha : 0 < a)
    (hs : Tendsto (fun R => conditional μ φ (A R) R) (𝓝[>] 0) (𝓝 b)) :
    Rate H c μ a := by
  have hb := sub_pos.mpr h.unfinished
  have hw := (h.tail g ht).div (hs.const_sub 1) hb.ne'
  rw [show a*((1-b)*constant H c)/(1-b) = a*constant H c by field_simp] at hw
  refine hw.congr' ?_
  filter_upwards [h.event,h.positive g ht ha] with R hR hm
  have he : 0 < μ.real (close φ R) := hm.trans_le (measureReal_mono sdiff_subset)
  have hh : μ.real (close φ R)-μ.real (A R) ≠ 0 := by
    rw [←measureReal_sdiff hR.2 hR.1]
    exact hm.ne'
  rw [Pi.div_apply]
  unfold pending conditional
  rw [measureReal_sdiff hR.2 hR.1,one_sub_div he.ne']
  field_simp

end Tidal.Shooting.Slow.Weight

end ThreeBody.Space
