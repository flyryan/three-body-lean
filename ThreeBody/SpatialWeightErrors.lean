module

public import ThreeBody.SpatialWeightEstimate

/-! # One-sided probability estimates at the cube root scale -/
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

/-- A term arbitrarily small compared with the successful interval
length, plus a negligible remainder, is negligible on the same scale. -/
lemma minor (g : Laws H c) {F : ℝ → ℝ} (he : 0 < ε)
    (h : ∀ δ > (0:ℝ), ∃ B : ℝ → ℝ,
       Tendsto (fun R => B R / R^((1:ℝ)/3)) (𝓝[>] 0) (𝓝 0) ∧
       ∀ᶠ R : ℝ in 𝓝[>] 0, F R ≤ δ*volume.real (close φ R) + B R) :
    ∀ᶠ R : ℝ in 𝓝[>] 0, F R / R^((1:ℝ)/3) < ε := by
  have hc := constant_pos g
  let δ := ε/2/constant H c
  obtain ⟨B,hB,hf⟩ := h δ (by unfold δ;positivity)
  have ht : Tendsto (fun R : ℝ => volume.real (close φ R)/R^((1:ℝ)/3))
      (𝓝[>] 0) (𝓝 (constant H c)) := close_length g
  have hu := (ht.const_mul δ).add hB
  have hl : δ*constant H c+0 < ε := by
    unfold δ
    rw [div_mul_cancel₀ _ hc.ne']
    linarith
  filter_upwards [hu.eventually (gt_mem_nhds hl),hf,self_mem_nhdsWithin] with R h₁ h₂ hr
  have hr' : 0 < R := hr
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right h₂ (by positivity)) ?_
  rwa [add_div,mul_div_assoc]

lemma deficit (g : Laws H c) (ha : 0 ≤ a) (ht : Flat μ H.tuned a)
    (hA : Event φ A) (he : 0 < ε) :
    ∀ᶠ R : ℝ in 𝓝[>] 0, (a*volume.real (A R) - μ.real (A R)) / R^((1:ℝ)/3) < ε := by
  apply minor g he
  intro δ hd
  obtain ⟨N,hb⟩ := bounds ha ht hd hA
  refine ⟨fun R => a*volume.real (head H (3*√R) N),?_,hb.mono fun _ p => p.1⟩
  simpa only [mul_zero,mul_div_assoc] using (thin_length H N).const_mul a

lemma surplus (g : Laws H c) (ha : 0 ≤ a) (ht : Flat μ H.tuned a)
    (hs : Sparse H μ) (hA : Event φ A) (he : 0 < ε) :
    ∀ᶠ R : ℝ in 𝓝[>] 0, (μ.real (A R) - a*volume.real (A R)) / R^((1:ℝ)/3) < ε := by
  apply minor g he
  intro δ hd
  obtain ⟨N,hb⟩ := bounds ha ht hd hA
  exact ⟨_,hs.thin_mass N,hb.mono fun _ p => p.2⟩

end Tidal.Shooting.Slow.Weight

end ThreeBody.Space
