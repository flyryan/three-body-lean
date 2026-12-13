module

public import ThreeBody.TimeFactors

/-! # Exact comparison with the energy-only syzygy bound in Theorem 2.1 of arXiv:2211.02512 -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open ThreeBody.Sundman
variable {M : Masses} {a b c h : ℝ}

/-- Equations (2.5) and (2.6) in arXiv:2211.02512 use G = 1.
Restoring G multiplies the mass factor by G. -/
def tsygvintsev (M : Masses) (h : ℝ) := π*(M.G*√2*TimeFactors.sigma M)/(h*√h)

theorem span_le (M : Masses) (hh : 0 < h) : spanBound M h ≤ tsygvintsev M h :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (TimeFactors.nonstrict M) pi_pos.le)
    (by positivity)

theorem span_eq_iff (M : Masses) (hh : 0 < h) :
    spanBound M h = tsygvintsev M h ↔ M.m₁ = M.m₂ ∧ M.m₂ = M.m₃ := by
  have hp : 0 < h*√h := by positivity
  rw [spanBound,tsygvintsev,div_left_inj₀ hp.ne',mul_right_inj' pi_pos.ne',TimeFactors.sharp]

theorem span_strict_iff (M : Masses) (hh : 0 < h) :
    spanBound M h < tsygvintsev M h ↔ ¬ (M.m₁ = M.m₂ ∧ M.m₂ = M.m₃) := by
  rw [lt_iff_le_and_ne,ne_eq,span_eq_iff M hh,and_iff_right (span_le M hh)]

theorem drop_half (M : Masses) (hh : 0 < h) : timeBound M h ≤ tsygvintsev M h / 2 := by
  have hs := span_le M hh
  rw [span_double] at hs
  linarith only [hs]

end ThreeBody.Release
