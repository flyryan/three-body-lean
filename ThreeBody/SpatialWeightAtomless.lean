module

public import ThreeBody.SpatialWeightExample

/-! # An atomless distribution with the expected density at the limiting velocity -/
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
theorem mixture_support (H : Curve φ) : mixture H intervalᶜ = 0 := by
  have he : adjust H ⁻¹' intervalᶜ ∩ source = ∅ := by
    ext u
    exact iff_of_false (fun h => h.1 (legal H h.2)) (by simp)
  rw [mixture_value H (show MeasurableSet intervalᶜ from MeasurableSet.compl measurableSet_Icc),he]
  simp

lemma mixture_singleton (H : Curve φ) (x : ℝ) : mixture H {x} = 0 := by
  have hu : (adjust H ⁻¹' {x} ∩ source).Subsingleton := by
    intro u hu v hv
    have he : H.contact 0+u^2 = x := hu.1
    have hf : H.contact 0+v^2 = x := hv.1
    have hs := hu.2.1
    have ht := hv.2.1
    nlinarith
  rw [mixture_value H (measurableSet_singleton x),hu.measure_zero volume,
    measure_mono_null inter_subset_left (measure_singleton x)]
  simp

theorem mixture_clear (H : Curve φ) : mixture H H.spectrum = 0 := by
  let _ : NullSingletonClass (mixture H) := ⟨mixture_singleton H⟩
  exact (Tube.countable H).measure_zero _

theorem mixture_flat (H : Curve φ) : Flat (mixture H) H.tuned 25 := by
  intro ε he
  have ht := abs_lt.mp H.aims.small
  have hi : interval ∈ 𝓝 H.tuned := Icc_mem_nhds ht.1 ht.2
  refine ⟨interval ∩ Iio (H.contact 0),inter_mem hi (gt_mem_nhds (H.above 0)),?_⟩
  intro E hE hm
  have he' : adjust H ⁻¹' E ∩ source = ∅ := by
    apply eq_empty_of_forall_notMem
    intro u hu
    have hh : H.contact 0+u^2 < H.contact 0 := (hE hu.1).2
    linarith [sq_nonneg u]
  rw [mixture_real H hm,he',inter_eq_left.mpr (hE.trans inter_subset_left),
    measureReal_empty,add_zero,sub_self,abs_zero]
  exact mul_nonneg he.le measureReal_nonneg

end Tidal.Shooting.Slow.Weight

end ThreeBody.Space
