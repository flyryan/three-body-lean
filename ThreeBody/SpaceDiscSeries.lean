module

public import ThreeBody.SpaceTaylor
public import ThreeBody.SpaceAnalyticCoord

/-! # The single complex disk series and the coefficient bound in 26 coordinates -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open Metric

theorem disc_series (f : ℂ → ComplexState) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hb : ∀ z, ‖z‖ < 1 → ‖f z‖ ≤ 2) :
    ∃ a : ℕ → ComplexState, (∀ m, ‖a m‖ ≤ 2) ∧ ∀ z : ℂ, ‖z‖ < 1 →
      HasSum (fun m => z^m • a m) (f z) ∧
        ∀ N : ℕ, ‖f z - ∑ m ∈ Finset.range N, z^m • a m‖ ≤ 2 * ‖z‖^N / (1 - ‖z‖) :=
  ⟨discCoeff f,discCoeff_certificate hf hb⟩

/-- Every entry has the same truncation guarantee and the same cutoff. -/
theorem disc_entry_error {f : ℂ → ComplexState} {C : ℝ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hb : ∀ z, ‖z‖ < 1 → ‖f z‖ ≤ C)
    {z : ℂ} (hz : ‖z‖ < 1) (N : ℕ) (i : Coord) :
    ‖f z i - ∑ m ∈ Finset.range N, z^m * discCoeff f m i‖ ≤
      C * ‖z‖^N / (1 - ‖z‖) := by
  have h := ((discCoeff_certificate hf hb).2 z hz).2 N
  simpa only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using
    (norm_le_pi_norm _ i).trans h

end ThreeBody.Space
