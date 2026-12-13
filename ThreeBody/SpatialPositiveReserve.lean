module

public import ThreeBody.SpatialPositiveGuard

/-! # A positive size guarantee from a strict deficit of inward speed -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

namespace PositiveTime
open ThreeBody.Sundman.RadialSeries
open ThreeBody.Sundman (kappa kappa_pos)

variable {I J : ℝ} {n : ℕ} {X V₀ : Triple3} {D : Set ℝ} {f : ℝ → Triple3}

/-- A rational lower bound when the available squared inward speed
has a positive lower estimate b greater than the measured square. -/
def reserve (I r b : ℝ) := I * ((b-r^2)/b)^2

lemma reserve_pos (hi : 0 < I) (hb : r^2 < b) : 0 < reserve I r b := by
  have h := (sq_nonneg _).trans_lt hb
  have he := sub_pos.mpr hb
  unfold reserve
  positivity

lemma reserve_le (hi : 0 < I) (hb : r^2 < b) : reserve I r b ≤ I := by
  have h := (sq_nonneg _).trans_lt hb
  have ha : 0 ≤ (b-r^2)/b := div_nonneg (sub_nonneg.mpr hb.le) h.le
  have hd : (b-r^2)/b ≤ 1 := (div_le_one h).mpr (sub_le_self _ (sq_nonneg _))
  exact mul_le_of_le_one_right hi.le (pow_le_one₀ ha hd)

lemma guard_growth (he : 0 ≤ e) (hj : 0 < J) (hle : J ≤ I) :
    guard e k J * √I ≤ guard e k I * √J := by
  have hf := sqrt_le_sqrt hle
  have hh := mul_le_mul_of_nonneg_left hf
    (show 0 ≤ 2*e*√J*√I by positivity)
  have hi := hj.trans_le hle
  unfold guard
  rw [←sq_sqrt hj.le,←sq_sqrt hi.le]
  simp only [sqrt_sq (sqrt_nonneg _)]
  linarith only [hh]

lemma reserve_bound (he : 0 ≤ e) (hk : 0 < k)
    (hj : 0 < J) (hle : J ≤ I)
    (hb : r^2 < b) (hg : b ≤ guard e k I)
    (hv : available e k I r ≤ guard e k J) :
    reserve I r b ≤ J := by
  have hi := hj.trans_le hle
  have hg₀ := guard_pos he hk hi
  have hb₀ := (sq_nonneg _).trans_lt hb
  have h₁ : (b-r^2)/b ≤ available e k I r / guard e k I := by
    apply (div_le_div_iff₀ hb₀ hg₀).mpr
    unfold available
    linarith only [mul_le_mul_of_nonneg_left hg (sq_nonneg r)]
  have h₂ : √I*((b-r^2)/b) ≤ √J := by
    refine (mul_le_mul_of_nonneg_left h₁ (sqrt_nonneg _)).trans ?_
    rw [←mul_div_assoc,div_le_iff₀ hg₀,mul_comm, mul_comm (√J)]
    exact (mul_le_mul_of_nonneg_right hv (sqrt_nonneg _)).trans (guard_growth he hj hle)
  have hp := sub_pos.mpr hb
  have hh := pow_le_pow_left₀ (by positivity) h₂ 2
  rw [mul_pow,sq_sqrt hi.le,sq_sqrt hj.le] at hh
  exact hh

end PositiveTime

end Horizon

end ThreeBody.Space
