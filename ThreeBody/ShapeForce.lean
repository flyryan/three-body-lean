module

public import ThreeBody.RoundFall

/-! # A quantitative estimate on the variation of the force with shape -/
@[expose] public section
noncomputable section
open Real
namespace ThreeBody.Round

/-- Each pair of side lengths contributes a nonnegative term. -/
def pair (x y : ℝ) := (x^2-y^2)*(1/y^3-1/x^3)

lemma pair_bound {x y s : ℝ} (hx : 0 < x) (hy : 0 < y) (hs : x^2+y^2 ≤ s) :
    3*(x^2-y^2)^2*(1/x+1/y) ≤ s^2*pair x y := by
  have h : 2*x*y ≤ s := by linarith only [hs,sq_nonneg (x-y)]
  have h₁ : 3*(x+y)^2*(x*y)^2 ≤ s^2*(x^2+x*y+y^2) := by
    have h₂ := pow_le_pow_left₀ (by positivity) h 2
    linarith only [mul_le_mul_of_nonneg_right h₂
      (show 0 ≤ x^2+x*y+y^2 by positivity),
      mul_nonneg (sq_nonneg (x-y)) (sq_nonneg (x*y))]
  have h₂ := mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ (x-y)^2*(x+y) by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < (x*y)^3 by positivity)
  convert! h₂ using 1
  · field_simp
    ring
  unfold pair
  field_simp
  ring

lemma pair_sum (x y z : ℝ) :
    (x-y)^2+(y-z)^2+(z-x)^2 ≤ 3*((x-y)^2+(z-x)^2) := by
  linarith only [sq_nonneg (2*x-y-z)]

def defect (x y z : ℝ) := (x^2-y^2)^2 + (y^2-z^2)^2 + (z^2-x^2)^2

lemma combine_at {x y z p q r m s : ℝ} (hp : m ≤ p) (hq : m ≤ q) (hr : m ≤ r)
    (hm : 0 < m) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxy : x^2+y^2 ≤ s) (hyz : y^2+z^2 ≤ s) (hzx : z^2+x^2 ≤ s) :
    m*defect x y z*(p/x+q/y+r/z) ≤ s^2 *
      (p*q*pair x y+q*r*pair y z+r*p*pair z x) := by
  have edge {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
      (hc : m ≤ c) (hd : m ≤ d) (hh : a^2+b^2 ≤ s) :
      3*m*(a^2-b^2)^2*(c/a+d/b) ≤ s^2*(c*d*pair a b) := by
    have hp' := hm.trans_le hc
    have hq' := hm.trans_le hd
    have hk := mul_le_mul_of_nonneg_left (pair_bound ha hb hh) (mul_pos hp' hq').le
    have hu := mul_le_mul_of_nonneg_left hd (show 0 ≤ (a^2-b^2)^2*(c/a) by positivity)
    have hv := mul_le_mul_of_nonneg_left hc (show 0 ≤ (a^2-b^2)^2*(d/b) by positivity)
    simp only [div_eq_mul_inv] at hk hu hv ⊢
    linarith only [hk,hu,hv]
  have ha := edge hx hy hp hq hxy
  have hb := edge hy hz hq hr hyz
  have hc := edge hz hx hr hp hzx
  have h₁ := mul_le_mul_of_nonneg_left (pair_sum (x^2) (y^2) (z^2))
    (mul_pos hm (div_pos (hm.trans_le hp) hx)).le
  have h₂ := mul_le_mul_of_nonneg_left (pair_sum (y^2) (z^2) (x^2))
    (mul_pos hm (div_pos (hm.trans_le hq) hy)).le
  have h₃ := mul_le_mul_of_nonneg_left (pair_sum (z^2) (x^2) (y^2))
    (mul_pos hm (div_pos (hm.trans_le hr) hz)).le
  unfold defect
  linarith only [ha,hb,hc,h₁,h₂,h₃]

lemma combine {x y z p q r m : ℝ} (hp : m ≤ p) (hq : m ≤ q) (hr : m ≤ r)
    (hm : 0 < m) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    m*defect x y z*(p/x+q/y+r/z) ≤ (x^2+y^2+z^2)^2 *
      (p*q*pair x y+q*r*pair y z+r*p*pair z x) := by
  exact combine_at hp hq hr hm hx hy hz
    (by linarith only [sq_nonneg z]) (by linarith only [sq_nonneg x])
    (by linarith only [sq_nonneg y])

theorem force_bound {x y z p q r m l : ℝ} (hp : m ≤ p) (hq : m ≤ q) (hr : m ≤ r)
    (hm : 0 < m) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hl : l = 1-2*defect x y z/(x^2+y^2+z^2)^2) :
    m/2*(1-l)*(p/x+q/y+r/z) ≤
      (p*x^2+q*y^2+r*z^2)*(p/x^3+q/y^3+r/z^3)-(p+q+r)*(p/x+q/y+r/z) := by
  have h : (p*x^2+q*y^2+r*z^2)*(p/x^3+q/y^3+r/z^3)-(p+q+r)*(p/x+q/y+r/z) =
      p*q*pair x y+q*r*pair y z+r*p*pair z x := by
    unfold pair
    field_simp
    ring
  rw [h,hl,sub_sub_cancel]
  have he := combine hp hq hr hm hx hy hz
  apply le_of_mul_le_mul_left _ (show 0 < (x^2+y^2+z^2)^2 by positivity)
  convert! he using 1
  have hs : 0 < x^2+y^2+z^2 := by positivity
  field_simp

end ThreeBody.Round
