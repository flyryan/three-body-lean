module

public import ThreeBody.PairThreshold

/-! # A polynomial condition on the triangle and two masses -/
@[expose] public section
noncomputable section
open Real Set
open scoped RealInnerProductSpace
namespace ThreeBody.Axis
open Round ThreeBody.Uniform

def spread (a b c : ℝ) := 2*((a-b)^2+(b-c)^2+(c-a)^2)
def test (m n a b c : ℝ) := 3*(m+n)*(a-c)+(m-n)*(3*b-(a+b+c))

def ForcesTurn (m n a b c : ℝ) :=
  0 < test m n a b c ∧ (m-n)^2*spread a b c < test m n a b c ^2

theorem square_test (m n a b c : ℝ) :
    ForcesTurn m n a b c ↔ |m-n| * √(spread a b c) < test m n a b c := by
  have hs : 0 ≤ spread a b c := by unfold spread; positivity
  have he : (|m-n| * √(spread a b c))^2 = (m-n)^2*spread a b c := by
    rw [mul_pow,sq_abs,sq_sqrt hs]
  have hh := mul_nonneg (abs_nonneg (m-n)) (sqrt_nonneg (spread a b c))
  rw [ForcesTurn,← he]
  exact ⟨fun h => lt_of_pow_lt_pow_left₀ 2 h.1.le h.2,
    fun h => ⟨hh.trans_lt h,pow_lt_pow_left₀ h hh (by decide)⟩⟩

/-- The choice of which way the middle-length side must turn is
independent of the masses. Ties at either end are allowed. -/
theorem between {a b c m n : ℝ} (hm : 0 < m) (hn : 0 < n)
    (ha : b ≤ a) (hb : c ≤ b) (hc : c < a) : ForcesTurn m n a b c := by
  have hs : 0 < spread a b c := by
    have := sq_pos_of_ne_zero (sub_ne_zero.mpr hc.ne)
    unfold spread
    positivity
  have h₁ : √(spread a b c) ≤ 2*(a+b-2*c) := by
    refine (sqrt_le_iff).mpr ⟨by linarith only [hc,hb],?_⟩
    unfold spread
    linarith only [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hc.le)]
  have h₂ : √(spread a b c) ≤ 2*(2*a-b-c) := by
    refine (sqrt_le_iff).mpr ⟨by linarith only [hc,ha],?_⟩
    unfold spread
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hc.le)]
  have hd : |m-n| < m+n :=
    abs_lt.mpr ⟨by linarith only [hm],by linarith only [hn]⟩
  rw [square_test]
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right hd (sqrt_pos.mpr hs))
  unfold test
  linarith only [mul_le_mul_of_nonneg_left h₁ hm.le,mul_le_mul_of_nonneg_left h₂ hn.le]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {Q : Bodies E}

theorem root_score (hq : triangle Q) :
    √(1-score Q) = √(spread (d12 Q) (d23 Q) (d13 Q))/sumSq Q := by
  have hs : 0 ≤ spread (d12 Q) (d23 Q) (d13 Q) := by unfold spread;positivity
  rw [score_eq hq,sub_sub_cancel]
  change √(spread (d12 Q) (d23 Q) (d13 Q)/(sumSq Q)^2) = _
  rw [sqrt_div hs,sqrt_sq (sum_pos hq).le]

theorem threshold_iff (M : Masses) (hq : triangle Q) :
    threshold M (score Q) < offset M Q ↔
      ForcesTurn M.m₂ M.m₃ (d12 Q) (d23 Q) (d13 Q) := by
  have hs := sum_pos hq
  have hz := (score_range hq).1
  rw [threshold,div_lt_iff₀ (normal_pos M),normalized M hq,band,
    div_lt_div_iff_of_pos_right (sqrt_pos.mpr hz),root_score hq,square_test,test]
  change _ ↔ _ < _ + (M.m₂-M.m₃)*(3*d23 Q-sumSq Q)
  field_simp
  constructor <;> intro h <;> linarith only [h]

end ThreeBody.Axis
