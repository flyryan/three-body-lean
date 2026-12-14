module

public import ThreeBody.SpatialEndpointAnswer
public import ThreeBody.SpatialEndpointExamples

/-! # Position tests that use equality at the calculated time and speed -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Enclosures.TimeExamples
set_option maxHeartbeats 4000000

/-- A rational query at time 2/3. The size clock has expired, but
the noncentral starting force certifies that this instant is regular or binary. -/
theorem date_improves :
    sameDate.advanced date_valid (2/3) 3 = false ∧
    sameDate.supported date_valid (2/3) 3 = true := by
  rw [Problem.supported,Problem.advanced,Problem.guaranteed,Problem.dateSafe,
    Problem.outcome,Problem.staticFuture,
    show sameDate.spin date_valid = false from scalene_spin _ _ _ date_valid]
  decide +kernel

/-- The test returns the opposite answer at the same time in the
symmetric example, whose maximal interval really does end there. -/
theorem missed_date (n : ℕ) : parabolic.supported parabolic_valid (2/3) n = false := by
  obtain ⟨_,_,H⟩ := parabolic.flight parabolic_valid
  by_contra! ht
  have h := parabolic.supported_ok parabolic_valid H (Bool.eq_true_of_not_eq_false ht)
  rw [ends_at_date H,mem_Iio] at h
  norm_num at h

theorem spinless_gain :
    edge.advanced edge_valid 12 3 = false ∧ edge.supported edge_valid 12 3 = true := by
  rw [Problem.supported,Problem.advanced,Problem.guaranteed,Problem.dateSafe,
    Problem.outcome,Problem.staticFuture,
    show edge.spin edge_valid = false from scalene_spin _ _ _ edge_valid]
  decide +kernel

theorem every_tolerance {D : Set ℝ} {f : ℝ → Triple3}
    (H : sameDate.Flight date_valid D f) (ε : ℚ) (he : 0 < ε) :
    ∃ y, sameDate.forecast date_valid (2/3) ε 3 = some y ∧ y.Correct ε (2/3) D f := by
  have hh := (sameDate.forecast_iff date_valid he).mpr date_improves.2
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp hh
  exact ⟨y,hy,by simpa using sameDate.forecast_ok date_valid H hy⟩

end Enclosures.TimeExamples

end ThreeBody.Space
