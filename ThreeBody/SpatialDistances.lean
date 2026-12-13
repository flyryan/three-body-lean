module

public import ThreeBody.SpatialHours
public import ThreeBody.SpatialAdaptive
public import ThreeBody.SpaceTightCost

/-! # A fixed amount of auxiliary time per change of center -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

open Steps
variable {δ ε : ℝ} {B A : Sphere} {m bits k₀ : ℕ} {l r' : ℚ} {back : Bool}

lemma pitch_lower (hd : 0 < δ) : δ/2 ≤ pitch δ := by
  rw [pitch,expanded,show ((1+1/2)/(1-1/2):ℝ) = 3 by norm_num]
  have h := binary_ternary_logs.2.2.1
  exact le_mul_of_one_le_right (by positivity) (by linarith)

lemma third (hd : 0 < δ) : pitch δ / 2 < expanded δ (1/3) := by
  rw [pitch,expanded,expanded,show ((1+1/2)/(1-1/2):ℝ) = 3 by norm_num,
    show ((1+1/3)/(1-1/3):ℝ) = 2 by norm_num,mul_div_assoc]
  obtain ⟨ha,_,_,hb⟩ := binary_ternary_logs
  exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

lemma log_growth (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2) :
    (b-a)/2 ≤ Real.log b - Real.log a := by
  have h := Real.log_le_sub_one_of_pos (div_pos ha (ha.trans_le hab))
  rw [Real.log_div ha.ne' (ha.trans_le hab).ne'] at h
  have hk : (b-a)/2 ≤ 1-a/b := by
    have hb' := ha.trans_le hab
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hb)]
  linarith only [h,hk]

lemma expanded_growth (hd : 0 < δ) (ha : -(1/2) ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2) :
    δ/2*(b-a) ≤ expanded δ b - expanded δ a := by
  have h := log_growth (a := 1+a) (b := 1+b) (by linarith) (by linarith) (by linarith)
  have k := log_growth (a := 1-b) (b := 1-a) (by linarith) (by linarith) (by linarith)
  rw [expanded,expanded,Real.log_div (by linarith) (by linarith),
    Real.log_div (by linarith) (by linarith),←mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith only [h,k]) (by positivity)

lemma residual_third (hd : 0 < δ) (h : |s| ≤ pitch δ / 2) : |compressed δ s| < 1/3 := by
  obtain ⟨hl,hr⟩ := abs_lt.mp (h.trans_lt (third hd))
  have he := expanded_compressed hd s
  have hm := (expanded_strict hd).monotoneOn
  have hi := abs_lt.mp (compressed_inside δ s)
  rw [abs_lt]
  constructor
  · by_contra! hn
    have hh := hm hi (show -(1/3:ℝ) ∈ Ioo (-1) 1 by constructor <;> norm_num) hn
    rw [he,expanded_neg] at hh
    exact hl.not_ge hh
  by_contra! hn
  have hh := hm (show (1/3:ℝ) ∈ Ioo (-1) 1 by constructor <;> norm_num) hi hn
  rw [he] at hh
  exact hr.not_ge hh

end Horizon

end ThreeBody.Space
