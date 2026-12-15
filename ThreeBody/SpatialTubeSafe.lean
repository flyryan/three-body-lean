module

public import ThreeBody.SpatialTubeLaw

/-! # Remove every launch without positive clearance at zero cost in length -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Tube
open Variation Spacing MeasureTheory
variable {k l b T s t δ ρ c a : ℝ} {φ : ℝ → ℝ}
open BoundedPair (lengthAt)
open Tilt (mass)
variable (H : Curve φ) {R : ℝ}

/-- The probability here refers to a uniform choice of k in the input
interval. No random perturbations are applied later. -/
def safe (H : Curve φ) (R : ℝ) := close φ R \ H.spectrum

lemma countable : H.spectrum.Countable :=
  (Set.countable_range H.contact).insert _

lemma negligible : volume H.spectrum = 0 := (countable H).measure_zero _

lemma measurable_safe (hR : R ≤ 1) : MeasurableSet (safe H R) :=
  (measurable_close H hR).diff (countable H).measurableSet

theorem same_length (R : ℝ) :
    volume.real (safe H R) = volume.real (close φ R) := by
  unfold safe Measure.real
  rw [measure_sdiff_null (negligible H)]

theorem flight (hk : k ∈ safe H R) (hR : R ≤ 1) :
    (∃ D f, MaximalFlight mass Tilt.initial (Tilt.velocity (φ k) k) D f) ∧
    ∀ D f, MaximalFlight mass Tilt.initial (Tilt.velocity (φ k) k) D f →
      (∃ t ≥ 0, t ∈ D ∧ lengthAt f t < R) ∧
      (∃ d > (0:ℝ), ∀ t ≥ 0, d ≤ lengthAt f t) ∧
      ∀ t ≥ 0, t ∈ D ∧ Sundman.ordinary (f t) := by
  obtain ⟨D,f,τ,C⟩ := H.catalog_exists hk.1.1
  refine ⟨⟨D,f,C.launch⟩,?_⟩
  intro E z run
  obtain ⟨σ,T⟩ := H.catalog_of_launch hk.1.1 run
  have ho : k ∉ range H.contact := fun h => hk.2 (Or.inr h)
  exact ⟨(every_flight H hk.1.1 hR run).mp hk.1,T.uniform.mpr hk.2,
    fun _ ht => ⟨(T.motion _ ht).1,(H.never T).mpr ho _ ht⟩⟩

lemma visits (R : ℝ) (hR : 0 < R) : 0 < volume.real (safe H R) := by
  rw [same_length]
  have he : ∃ δ > (0:ℝ), 254/1000*δ^2 < R ∧ δ < 1/200 := by
    have hh := (hsmall.pow 2).const_mul (254/1000)
    rw [zero_pow (by decide : 2 ≠ (0:ℕ)),mul_zero] at hh
    exact ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
      ((hh.eventually (gt_mem_nhds hR)).and
      (hsmall.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/200))))).exists
  obtain ⟨δ,hδ,hq,hs⟩ := he
  have hi : Icc (H.contact 0-δ) (H.contact 0+δ) ⊆ close φ R := by
    intro k hk
    have hk' : |k| ≤ 1/100 := by
      have ht := abs_le.mp (H.tight 0)
      rw [mem_Icc] at hk
      rw [abs_le];constructor <;> linarith
    obtain ⟨G⟩ := H.pull hk'
    have hl : H.margin k ≤ δ := by
      apply (H.margin_pass k 0).trans
      rw [mem_Icc] at hk
      rw [abs_le];constructor <;> linarith
    refine from_min G (lt_of_le_of_lt ?_ hq)
    exact (H.all_time G).2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (H.nonnegative k) hl 2) (by norm_num))
  refine lt_of_lt_of_le ?_ (measureReal_mono hi (close_finite φ R))
  rw [window _ hδ.le]
  positivity

end Tidal.Shooting.Slow.Tube

end ThreeBody.Space
