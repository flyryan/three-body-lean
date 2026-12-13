module

public import ThreeBody.SpaceDiscSeries

/-! # Uniqueness of an arbitrary disk expansion, and its coordinate projections -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open Metric
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

def fromCoefficients (a : ℕ → F) : FormalMultilinearSeries ℂ ℂ F :=
  fun m => ContinuousMultilinearMap.mkPiRing ℂ (Fin m) (a m)

lemma fromCoefficients_eq (a : ℕ → F) (m : ℕ) :
    (fromCoefficients a).coeff m = a m := by
  simp [FormalMultilinearSeries.coeff,fromCoefficients]

lemma fromCoefficients_series {f : ℂ → F} {a : ℕ → F}
    (hs : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun m => z^m • a m) (f z)) :
    HasFPowerSeriesAt f (fromCoefficients a) 0 := by
  apply hasFPowerSeriesAt_iff'.mpr
  filter_upwards [ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1)] with z hz
  simpa only [sub_zero,fromCoefficients_eq] using hs z (by simpa [mem_ball] using hz)

theorem discCoeff_unique [CompleteSpace F] {f : ℂ → F} {a : ℕ → F}
    (hf : DifferentiableOn ℂ f (ball 0 1))
    (hs : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun m => z^m • a m) (f z)) :
    discCoeff f = a := by
  have he := (fromCoefficients_series (fun z hz => discCoeff_sum hf (z := z) hz)
    ).eq_formalMultilinearSeries (fromCoefficients_series hs)
  funext m
  rw [← fromCoefficients_eq (discCoeff f) m, he, fromCoefficients_eq]

lemma discCoord_diff {f : ℂ → ComplexState} (hf : DifferentiableOn ℂ f (ball 0 1))
    (i : Coord) : DifferentiableOn ℂ (fun z => f z i) (ball 0 1) :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Coord => ℂ) i).differentiable.comp_differentiableOn hf

lemma discCoeff_apply {f : ℂ → ComplexState} (hf : DifferentiableOn ℂ f (ball 0 1))
    (m : ℕ) (i : Coord) : discCoeff (fun z => f z i) m = discCoeff f m i := by
  suffices he : discCoeff (fun z => f z i) = fun k => discCoeff f k i from congrFun he m
  apply discCoeff_unique (discCoord_diff hf i)
  intro z hz
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Coord => ℂ) i).hasSum
    (discCoeff_sum hf hz)

end ThreeBody.Space
