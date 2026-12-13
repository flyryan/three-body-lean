module

public import ThreeBody.RadialSeriesUpper

/-! # Sharper explicit bounds for the first total collision -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Sundman.RadialSeries

variable {e k r d t x y z a b f v u T s : ℝ} {n m : ℕ} {I R U B : ℝ → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Masses} {Q V : Bodies E} {q w : ℝ → Bodies E}

lemma physical_ratio (H : Total M T q w) (he : 0 ≤ M.energyOf (q 0) (w 0)) :
    2*M.energyOf (q 0) (w 0)*M.spread (q 0) < (M.inward (q 0) (w 0))^2 := by
  have hi := size_pos M H.start
  have hp := kappa_pos M
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) (H.radial_bound he)

theorem from_data (H : Total M T q w) (he : 0 ≤ M.energyOf (q 0) (w 0)) :
    earliest M (q 0) (w 0) =
      initialTime (M.energyOf (q 0) (w 0)) (M.spread (q 0)) (M.inward (q 0) (w 0)) :=
  fitted_time he (size_pos M H.start) (inward_everywhere H he
    (left_mem_Ico.mpr H.time) H.start) ((kappa_pos M).trans_le (fitted_ge H he))

theorem direct_lower (H : Total M T q w) (he : 0 ≤ M.energyOf (q 0) (w 0)) :
    2*M.spread (q 0)/(3*M.inward (q 0) (w 0)) ≤ T := by
  have h := (dates H he).1
  rw [from_data H he] at h
  exact (initial_lower_bound he (size_pos M H.start)
    (H.inward_start he) (physical_ratio H he)).trans h

/-- Positive energy improves both the basic inward-time estimate
and the mass-only upper deadline, even for a pure contraction. -/
theorem positive_bounds (H : Total M T q w) (he : 0 < M.energyOf (q 0) (w 0)) :
    2*M.spread (q 0)/(3*M.inward (q 0) (w 0)) < T ∧
    T < 2 * clock (M.spread (q 0)) / (3 * √(2*kappa M)) := by
  have h := dates H he.le
  have hi := size_pos M H.start
  rw [from_data H he.le] at h
  exact ⟨(positive he hi (H.inward_start he.le)
    (physical_ratio H he.le)).1.trans_le h.1,
    h.2.trans_lt (shorter he (kappa_pos M) hi)⟩

theorem zero_bounds (H : Total M T q w) (he : M.energyOf (q 0) (w 0) = 0) :
    earliest M (q 0) (w 0) = 2*M.spread (q 0)/(3*M.inward (q 0) (w 0)) ∧
    latest M (q 0) (w 0) = 2 * clock (M.spread (q 0)) / (3 * √(2*kappa M)) := by
  have hi := size_pos M H.start
  rw [from_data H he.ge,latest,he]
  exact ⟨parabolic hi (H.inward_start he.ge),parabolic_upper (kappa_pos M) hi⟩

end ThreeBody.Sundman.RadialSeries
