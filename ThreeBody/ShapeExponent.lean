module

public import ThreeBody.ShapeLaunch

/-! # A power law for the departure from an equilateral shape -/
@[expose] public section
noncomputable section
open Set Real
namespace ThreeBody
open Round
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {Q V : Bodies E} {b : E} {T L : ℝ} {n : ℕ}

/-- A sufficient exponent computable from masses and an energy factor.
Use L = 1 for nonpositive centered energies. -/
def Masses.exponent (M : Masses) (L : ℝ) (n : ℕ) :=
  2*M.factor*L ≤ (n:ℝ)*M.light^2

theorem Masses.exponent_exists (M : Masses) (L : ℝ) : ∃ n, M.exponent L n := by
  obtain ⟨n,hn⟩ := exists_nat_ge (2*M.factor*L/M.light^2)
  exact ⟨n,(div_le_iff₀ (sq_pos_of_pos M.light_pos)).mp hn⟩

theorem Masses.exponent.pos (h : M.exponent L n) (hl : 1 ≤ L) : 0 < n := by
  have h₁ := mul_pos (mul_pos (show (0:ℝ) < 2 by norm_num) M.factor_pos)
    (zero_lt_one.trans_le hl)
  have h₂ : (0:ℝ) < n := pos_of_mul_pos_left (h₁.trans_le h) (sq_nonneg _)
  exact_mod_cast h₂

theorem Collapse.shape_differential (H : Collapse M Q b T V) (hq : triangle Q)
    (hl : 1 ≤ L) (hn : M.exponent L n)
    (hb : coeff M.light L*(1-score Q)*M.inward Q V ≤ M.shapeRate Q V) :
    2 * M.inward Q V * (1-score Q) * score Q ≤
      (n:ℝ) * M.spread Q * Round.rate Q V := by
  obtain ⟨hz,he⟩ := score_range hq
  have hr : 0 ≤ Round.rate Q V :=
    div_nonneg (mul_nonneg (by norm_num) (H.gain_sign hq).1) (pow_pos (Round.half_pos hq) 3).le
  have hi := Sundman.size_pos M (Sundman.ordinary_triangle M hq)
  have hm := M.light_pos
  have hf := M.factor_pos
  have hl' := zero_lt_one.trans_le hl
  rcases le_total (M.inward Q V) 0 with hh|hh
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hh)
      (sub_nonneg.mpr he)) hz.le) (by positivity)
  have hs := M.shape_rate_eq Q V hq
  have hx := mul_le_mul_of_nonneg_left (M.small Q)
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hr)
  have hu := mul_le_mul_of_nonneg_left hb (mul_pos (by norm_num : (0:ℝ) < 2) hz).le
  rw [coeff,div_mul_eq_mul_div,div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀
    (show 0 < 4*L by positivity)] at hu
  have hv : M.light*score Q*(1-score Q)*M.inward Q V ≤
      2*L*Round.rate Q V*M.factor*half Q := by
    linarith only [hu,congrArg (fun z => z*L) hs]
  have hw := mul_le_mul_of_nonneg_left hv (show 0 ≤ (n:ℝ)*M.light by positivity)
  have hg := mul_le_mul_of_nonneg_right (show 2*M.factor*L ≤ (n:ℝ)*M.light^2 from hn)
    (mul_nonneg (mul_nonneg hz.le (sub_nonneg.mpr he)) hh)
  apply le_of_mul_le_mul_left _ (mul_pos hl' hf)
  linarith only [hw,hg,mul_le_mul_of_nonneg_left hx (mul_pos hl' hf).le]

namespace Round

/-- A dimensionless measure, zero exactly on the equilateral shape. -/
def deviation (Q : Bodies E) := (1-score Q) / score Q

lemma dev_nonneg (hq : triangle Q) : 0 ≤ deviation Q :=
  div_nonneg (sub_nonneg.mpr (score_range hq).2) (score_range hq).1.le

theorem dev_eq_zero (hq : triangle Q) : deviation Q = 0 ↔ Uniform.equilateral Q := by
  rw [deviation,div_eq_zero_iff,or_iff_left (score_range hq).1.ne',sub_eq_zero,eq_comm,perfect hq]

end Round
end ThreeBody
