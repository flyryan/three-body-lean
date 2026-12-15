module

public import ThreeBody.SpatialWeightNeighborhood

/-! # The sampling error over an arbitrary family of close launches -/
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
/-- The finite part of the spectrum can cost us its sampling mass.
Its ordinary length already vanishes on the scale of the main term. -/
lemma split_error (H : Curve φ) (ha : 0 ≤ a) (he : 0 ≤ ε)
    (hsub : E ⊆ close φ R) (N : ℕ)
    (hb : |μ.real (E \ head H (3*√R) N) - a*volume.real (E \ head H (3*√R) N)| ≤
      ε*volume.real (E \ head H (3*√R) N)) :
    a*volume.real E - μ.real E ≤
      ε*volume.real (close φ R) + a*volume.real (head H (3*√R) N) ∧
    μ.real E - a*volume.real E ≤
      ε*volume.real (close φ R) + μ.real (head H (3*√R) N) := by
  let B := head H (3*√R) N
  have hf : volume E ≠ ⊤ :=
    ne_top_of_le_ne_top (close_finite φ R) (measure_mono hsub)
  have ht : volume B ≠ ⊤ := Tube.finite H (Tube.inside H _ N)
  have hl : ε*volume.real (E \ B) ≤ ε*volume.real (close φ R) :=
    mul_le_mul_of_nonneg_left
      (measureReal_mono (sdiff_subset.trans hsub) (close_finite φ R)) he
  have ht₁ : a*volume.real (E ∩ B) ≤ a*volume.real B :=
    mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right ht) ha
  have ht₂ : μ.real (E ∩ B) ≤ μ.real B := measureReal_mono inter_subset_right
  have hz₁ : 0 ≤ μ.real (E ∩ B) := measureReal_nonneg
  have hz₂ : 0 ≤ a*volume.real (E ∩ B) := mul_nonneg ha measureReal_nonneg
  rw [←measureReal_sdiff_add_inter (s:=E) (measurable_head H (3*√R) N) hf,
    ←measureReal_sdiff_add_inter (μ:=μ) (s:=E) (measurable_head H (3*√R) N)]
  change |μ.real (E \ B) - a*volume.real (E \ B)| ≤ ε*volume.real (E \ B) at hb
  rcases abs_le.mp hb with ⟨hn,hp⟩
  dsimp [B] at *
  constructor <;> linarith

variable {A : ℝ → Set ℝ}

lemma bounds (ha : 0 ≤ a) (ht : Flat μ H.tuned a) (he : 0 < ε) (hA : Event φ A) :
    ∃ N : ℕ, ∀ᶠ R : ℝ in 𝓝[>] 0,
      a*volume.real (A R) - μ.real (A R) ≤
        ε*volume.real (close φ R) + a*volume.real (head H (3*√R) N) ∧
      μ.real (A R) - a*volume.real (A R) ≤
        ε*volume.real (close φ R) + μ.real (head H (3*√R) N) := by
  obtain ⟨U,hu,hb⟩ := ht ε he
  obtain ⟨N,hN⟩ := gather hu
  refine ⟨N,?_⟩
  filter_upwards [hN,hA] with R hr h
  refine split_error H ha he.le h.2 N (hb _ ?_ (h.1.diff (measurable_head ..)))
  exact fun _ hk => hr ⟨h.2 hk.1,hk.2⟩

end Tidal.Shooting.Slow.Weight

end ThreeBody.Space
