import FastRowFinal

/-! Analytic limiting cycles, including either sign of the sampling rate. -/
namespace Three.FastTurn
noncomputable section
open Filter Topology Set PoleClock FastMesh FastRow
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {O U : Set E} {J : Set ℝ} {M : Submodule ℝ (ℝ → ℝ)}
variable {f g : ℝ × E → ℝ → ℝ} {x : E} {t : ℝ}
variable {a b c d P : ℝ} {K : E → E}

/-- Only the range of the Kepler time on a single traversal matters. -/
structure Lap (O : Set E) (K : E → E) (x : E) extends Cycle O K x where
  len : 0 < period
  bounds : ∀ r ∈ Icc 0 period, date 0 ≤ date r ∧ date r ≤ date period

namespace Lap
variable (l : Lap O K x)

def shift (c s : ℝ) := (l.date s - l.date 0)/c

theorem begin_at (c : ℝ) : l.shift c 0 = 0 := by simp [shift]

theorem shift_ne (j : c ≠ 0) : l.shift c l.period ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr l.gain) j

theorem shifted (m : t ∈ Ioo a b) (j : t+l.shift c l.period ∈ Ioo a b)
    (r : ℝ) (k : r ∈ Icc 0 l.period) : t+l.shift c r ∈ Ioo a b := by
  obtain ⟨u,v⟩ := l.bounds r k
  have w : t+l.shift c r ∈ uIcc t (t+l.shift c l.period) := by
    rcases le_total 0 c with h|h
    · apply mem_uIcc_of_le
      · exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr u) h)
      · exact add_le_add_right (div_le_div_of_nonneg_right (sub_le_sub v le_rfl) h) _
    · apply mem_uIcc_of_ge
      · simp only [shift,div_eq_mul_inv]
        exact add_le_add_right (mul_le_mul_of_nonpos_right (sub_le_sub v le_rfl)
          (inv_nonpos.mpr h)) _
      · exact add_le_of_nonpos_right (div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr u) h)
  exact ordConnected_Ioo.uIcc_subset m j w

theorem analytic (c : ℝ) (r : ℝ) : AnalyticAt ℝ (l.shift c) r :=
  ((l.time r (mem_univ _ )).sub (analyticAt_const (v:=l.date 0))).div_const

theorem deriv_shift (c : ℝ) (r : ℝ) :
    HasDerivAt (l.shift c) (deriv l.date r / c) r :=
  (((l.time _ (mem_univ _)).differentiableAt.hasDerivAt).sub_const _).div_const _

end Lap

end
end Three.FastTurn
