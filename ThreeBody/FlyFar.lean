module

public import ThreeBody.FlyReference

/-! # Outer forces and binding when the third body is high above the pair -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

def loose (p : Phase) := 1/5 ≤ drift p ∧ length p ≤ 100
def high (p : Phase) := 10000 ≤ height p ∧ length p ≤ 100

lemma height_le (p : Phase) : height p ≤ ‖outer p‖ :=
  (le_abs_self _).trans (Complex.abs_im_le_norm _)

lemma sides {p : Phase} (h : high p) :
    height p/2 ≤ ‖minus p‖ ∧ height p/2 ≤ ‖plus p‖ := by
  have hu : ‖(1/2:ℝ) • base p‖ = length p/2 := by
    rw [norm_smul,base_norm,Real.norm_of_nonneg (by norm_num)]
    ring
  have ha := norm_le_norm_sub_add (outer p) ((1/2:ℝ) • base p)
  have hb := norm_le_norm_sub_add (outer p) (-((1/2:ℝ) • base p))
  rw [sub_neg_eq_add,norm_neg] at hb
  unfold minus plus
  constructor <;> linarith only [h.1,h.2,height_le p,hu,ha,hb]

lemma pull_far {x : ℂ} (ha : 0 < a) (hx : a/2 ≤ ‖x‖) :
    ‖pull x‖ ≤ 4/a^2 := by
  have h := (half_pos ha).trans_le hx
  rw [pull,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (pow_pos h 3)).le]
  have hu := pow_le_pow_left₀ (half_pos ha).le hx 2
  field_simp
  nlinarith only [hu]

lemma forces_far {p : Phase} (h : high p) :
    ‖tide p‖ ≤ 4/height p^2 ∧ ‖gravity p‖ ≤ 12/height p^2 := by
  have hh : 0 < height p := lt_of_lt_of_le (by norm_num) h.1
  obtain ⟨ha,hb⟩ := sides h
  have hw := add_le_add (pull_far hh ha) (pull_far hh hb)
  rw [tide,gravity,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),abs_of_nonpos (by norm_num : (-3:ℝ)/2 ≤ 0)]
  constructor
  · linarith only [(norm_sub_le _ _).trans hw]
  rw [show (12:ℝ)/height p^2 = 3 * (4/height p^2) by ring]
  linarith only [(norm_add_le _ _).trans hw]

lemma tight {p : Phase} (hh : high p) (he : energy p < -1/30) (hd : defect p = 1) :
    innerEnergy p < -1/50 ∧ length p < 50 := by
  have hu (x : ℂ) (hx : height p/2 ≤ ‖x‖) : ‖x‖⁻¹ ≤ 1/5000 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hh.1,hx])
  have hi : innerEnergy p < -1/50 := by
    unfold energy at he
    linarith only [he,hu _ (sides hh).1,hu _ (sides hh).2,sq_nonneg ‖speed p‖]
  refine ⟨hi,?_⟩
  by_contra! ha
  have hv : 0 < length p := lt_of_lt_of_le (by norm_num) ha
  unfold defect at hd
  linarith only [mul_lt_mul_of_pos_right hi hv,sq_nonneg ‖rate p‖,hd,ha]

lemma near_of_high {p : Phase} (hd : 0 < d) (hy : 200 < d*height p) (hh : high p) :
    near d p := by
  have ha := abs_real_inner_le_norm (base p) (outer p)
  have hx := hh.2
  rw [← base_norm] at hx
  have hb := ha.trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hs : √3 < 2 := by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hz := hy.trans_le (mul_le_mul_of_nonneg_left (height_le p) hd.le)
  have hp : 0 < ‖outer p‖ := lt_of_lt_of_le (by norm_num : (0:ℝ) < 10000)
    (hh.1.trans (height_le p))
  unfold near CloseToCircle
  linarith only [mul_lt_mul_of_pos_right hz hp,
    mul_le_mul_of_nonneg_right hs.le (abs_nonneg ⟪base p,outer p⟫),hb,
    mul_nonneg hd.le (sq_nonneg ‖base p‖)]

end ThreeBody.Release.Escape.Lift
