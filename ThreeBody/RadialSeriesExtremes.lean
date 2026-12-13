module

public import ThreeBody.RadialSeriesLatest
public import ThreeBody.RadialEquality
public import ThreeBody.ParabolicClock

/-! # Equilateral starts characterize the upper endpoint for nonnegative energy -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Sundman.RadialSeries

variable {e k r d t x y z a b f v u T s : ℝ} {n m : ℕ} {I R U B : ℝ → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Masses} {Q V : Bodies E} {q w : ℝ → Bodies E}


theorem fitted_eq (H : Total M T q w) (he : 0 ≤ M.energyOf (q 0) (w 0)) :
    fitted M (q 0) (w 0) = kappa M ↔ Uniform.equilateral (q 0) := by
  have hh : EventuallyCollides M (q 0) (w 0) := ⟨T,q,w,H,rfl,rfl⟩
  have hi := size_pos M H.start
  constructor
  · intro h
    have h₁ := (effective_le hi).mp (le_of_eq h)
    rw [←neg_sq,←Masses.inward] at h₁
    exact (hh.rigid he h₁).1
  intro hq
  have hr := (radial_eq hi (inward_everywhere H he (left_mem_Ico.mpr H.time)
    H.start)).mpr (hh.contracts hq he)
  refine le_antisymm ((effective_le hi).mpr ?_) (fitted_ge H he)
  rw [hr,at_equilateral M H.start hq]
  unfold Masses.energyOf
  linarith only [congrArg (fun x => M.binding (q 0)*x) (sq_sqrt hi.le)]

/-- Among actual total approaches the upper endpoint is attained
precisely by an equilateral starting configuration. -/
theorem slowest_iff (H : Total M T q w) (he : 0 ≤ M.energyOf (q 0) (w 0)) :
    T = latest M (q 0) (w 0) ↔ Uniform.equilateral (q 0) := by
  obtain ⟨W,hw,A⟩ := H.scalar
  have h := latest_iff A he (kappa_pos M) (binding_floor H) (kinetic H A)
    (left_mem_Ico.mpr H.time)
  rw [sub_zero,hw,mul_zero,add_zero] at h
  exact h.trans (fitted_eq H he)

theorem strictly_earlier (H : Total M T q w) (he : 0 ≤ M.energyOf (q 0) (w 0))
    (hn : ¬Uniform.equilateral (q 0)) : T < latest M (q 0) (w 0) :=
  (dates H he).2.lt_of_ne fun h => hn ((slowest_iff H he).mp h)

theorem both_equal (H : Total M T q w) (he : 0 ≤ M.energyOf (q 0) (w 0))
    (hq : Uniform.equilateral (q 0)) :
    T = earliest M (q 0) (w 0) ∧ T = latest M (q 0) (w 0) := by
  have h := (slowest_iff H he).mpr hq
  exact ⟨by rw [earliest,(fitted_eq H he).mpr hq]; exact h,h⟩

end ThreeBody.Sundman.RadialSeries
