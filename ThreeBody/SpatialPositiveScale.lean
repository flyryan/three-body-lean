module

public import ThreeBody.SpatialPositiveCriterion

/-! # How the finite lower clocks shrink with the size of the system -/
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

lemma scale_cross (he : 0 ≤ e) (hk : 0 < k)
    (ha : 0 < a) (h : a ≤ b) : Sundman.RadialSeries.scale e k a * b ≤ Sundman.RadialSeries.scale e k b * a := by
  have hb := ha.trans_le h
  have h₁ : √a/√(2*(e*a+k)) ≤ √b/√(2*(e*b+k)) := by
    rw [← sq_le_sq₀ (by positivity) (by positivity),div_pow,div_pow,sq_sqrt ha.le,
      sq_sqrt hb.le,sq_sqrt (by positivity),sq_sqrt (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h hk.le]
  rw [Sundman.RadialSeries.scale,Sundman.RadialSeries.scale]
  convert! mul_le_mul_of_nonneg_left h₁ (show 0 ≤ a*b by positivity) using 1 <;> ring

lemma fraction_grows (he : 0 ≤ e) (hk : 0 < k) (ha : 0 < a) (h : a ≤ b) :
    Sundman.RadialSeries.fraction e k a ≤ Sundman.RadialSeries.fraction e k b := by
  have hb := ha.trans_le h
  rw [Sundman.RadialSeries.fraction,Sundman.RadialSeries.fraction,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg he hk.le)]

theorem lower_ratio (he : 0 ≤ e) (hk : 0 < k)
    (hj : 0 < J) (hle : J ≤ I) (n : ℕ) :
    Sundman.RadialSeries.lower n e k J * √I ≤ Sundman.RadialSeries.lower n e k I * √J := by
  have nr := sqrt_pos.mpr hj
  have h := sqrt_le_sqrt hle
  have hi := nr.trans_le h
  unfold Sundman.RadialSeries.lower
  induction n with
  | zero => simp [partialTime]
  | succ n ih =>
    rw [partial_add,partial_add,add_mul _ _ (√I),add_mul _ _ (√J)]
    apply add_le_add ih
    have hp := pow_le_pow_left₀ (fraction_range he hk nr.le).1
      (fraction_grows he hk nr h) n
    have hm := mul_le_mul (scale_cross he hk nr h) hp
      (pow_nonneg (fraction_range he hk nr.le).1 _)
      (mul_nonneg (Sundman.RadialSeries.scale_pos he hk hi).le nr.le)
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [hm]

end PositiveTime

end Horizon

end ThreeBody.Space
