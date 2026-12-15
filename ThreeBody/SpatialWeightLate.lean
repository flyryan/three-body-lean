module

public import ThreeBody.SpatialWeightObservation

/-! # The sampling mass of all successes still to come -/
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
variable {A : ℝ → Set ℝ}

omit [IsFiniteMeasure μ] in
/-- Control on the tail requires no hypothesis about the individual collision velocities. -/
lemma Focus.agree (hf : Focus H.tuned A) (g : Laws H c) (ht : Flat μ H.tuned a)
    (hA : Event φ A) :
    Tendsto (fun R => (μ.real (A R) - a*volume.real (A R))/R^((1:ℝ)/3)) (𝓝[>] 0) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hs : ∀ᶠ R : ℝ in 𝓝[>] 0,
      |μ.real (A R) - a*volume.real (A R)| / R^((1:ℝ)/3) < ε := by
    apply minor g he
    intro δ hd
    obtain ⟨U,hu,hb⟩ := ht δ hd
    refine ⟨fun _ => 0,by simp,?_⟩
    filter_upwards [hA,hf _ hu] with R hr h
    rw [add_zero]
    exact (hb _ h hr.1).trans
      (mul_le_mul_of_nonneg_left (measureReal_mono hr.2 (close_finite φ R)) hd.le)
  filter_upwards [hs,self_mem_nhdsWithin] with R hh hr
  have hr' : 0 < R := hr
  rwa [Real.dist_eq,sub_zero,abs_div,abs_of_pos (by positivity : 0 < R^((1:ℝ)/3))]

def pending (φ : ℝ → ℝ) (A : ℝ → Set ℝ) (R : ℝ) : Set ℝ := close φ R \ A R

lemma Observation.length (h : Observation φ A b) (g : Laws H c) :
    Tendsto (fun R => volume.real (pending φ A R)/R^((1:ℝ)/3))
      (𝓝[>] 0) (𝓝 ((1-b)*constant H c)) := by
  have hh := (h.seen.const_sub 1).mul (close_length g)
  refine hh.congr' ?_
  filter_upwards [h.event,self_mem_nhdsWithin] with R ha hr
  have hv := visits H R hr
  rw [same_length] at hv
  unfold pending conditional
  rw [measureReal_sdiff ha.2 ha.1 (close_finite φ R)]
  field_simp

omit [IsFiniteMeasure μ] in
theorem Observation.tail (h : Observation φ A b) (g : Laws H c)
    (ht : Flat μ H.tuned a) :
    Tendsto (fun R => μ.real (pending φ A R)/R^((1:ℝ)/3))
      (𝓝[>] 0) (𝓝 (a*((1-b)*constant H c))) := by
  have hu := (h.postponed.focus H).agree g ht (h.event.complement H)
  have hw := hu.add ((h.length g).const_mul a)
  rw [zero_add] at hw
  refine hw.congr fun R => ?_
  unfold pending
  rw [sub_div,mul_div_assoc,sub_add_cancel]

end Tidal.Shooting.Slow.Weight

end ThreeBody.Space
