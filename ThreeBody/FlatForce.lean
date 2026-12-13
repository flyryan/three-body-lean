module

public import ThreeBody.FlatBand

/-! # The torque coefficient has a definite sign and magnitude on a thin triangle -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Binary
open Axis ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r u h d a b c k p l : ℝ} {q v : ℝ → Bodies E} {M : Masses} {Q V : Bodies E}

lemma squared_gap (hp : 0 < p) (ha : p ≤ a) (hb : p ≤ b) (hc : p ≤ c)
    (hm : b ≤ max a c) (hf : heron a b c < p^4) :
    p^2 ≤ a^2-c^2 ∨ p^2 ≤ c^2-a^2 := by
  have h₁ := pow_le_pow_left₀ hp.le ha 2
  have h₂ := pow_le_pow_left₀ hp.le hb 2
  have h₃ := pow_le_pow_left₀ hp.le hc 2
  have hh : 2*p^2 ≤ 2*(a^2+c^2)-b^2 := by
    rcases le_max_iff.mp hm with h|h <;>
      linarith only [h₁,h₃,sq_nonneg p,pow_le_pow_left₀ (hp.le.trans hb) h 2]
  have hw := mul_le_mul h₂ hh (by positivity) (sq_nonneg _)
  by_contra! h
  have hl : |a^2-c^2| < p^2 := abs_lt.mpr ⟨by linarith only [h.2],h.1⟩
  have he := pow_lt_pow_left₀ hl (abs_nonneg _) (by decide : 2 ≠ 0)
  rw [sq_abs] at he
  unfold heron at hf
  linarith only [hw,hf,he]

lemma inverse_gap (hp : 0 < p) (ha : p ≤ a) (hc : p ≤ c)
    (hu : a ≤ d) (hv : c ≤ d) (hs : p^2 ≤ a^2-c^2) :
    p^3/d^6 ≤ (c^3)⁻¹-(a^3)⁻¹ := by
  have ha' := hp.trans_le ha
  have hc' := hp.trans_le hc
  have hd := ha'.trans_le hu
  have hh : c ≤ a := le_of_sq_le_sq
    (by linarith only [hs,sq_nonneg p]) ha'.le
  have h₁ : p^3 ≤ a^3-c^3 := by
    linarith only [mul_le_mul hc hs (sq_nonneg _) hc'.le,
      mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hh)]
  have h₂ := mul_le_mul (pow_le_pow_left₀ ha'.le hu 3)
    (pow_le_pow_left₀ hc'.le hv 3) (by positivity) (by positivity)
  have h₃ : a^3*c^3 ≤ d^6 := by linarith only [h₂]
  calc
    _ ≤ p^3/(a^3*c^3) := div_le_div_of_nonneg_left (by positivity) (by positivity) h₃
    _ ≤ (a^3-c^3)/(a^3*c^3) := div_le_div_of_nonneg_right h₁ (by positivity)
    _ = _ := by field_simp

def factor (M : Masses) := M.G*M.m₁/(M.m₂+M.m₃)
def floorForce (M : Masses) (p d : ℝ) := factor M * (p^3/d^6)
lemma factor_pos (M : Masses) : 0 < factor M :=
  div_pos (mul_pos M.grav M.h₁) (add_pos M.h₂ M.h₃)

lemma floorForce_pos (M : Masses) (hp : 0 < p) (hd : 0 < d) : 0 < floorForce M p d :=
  mul_pos (factor_pos M) (by positivity)

omit [InnerProductSpace ℝ E] in
theorem large_force (M : Masses) (hp : 0 < p) (ha : SeparatedBy p (distances Q))
    (hd : ‖distances Q‖ ≤ d)
    (hm : (distances Q).2.1 ≤ max (distances Q).1 (distances Q).2.2)
    (hf : areaSq (distances Q) < p^4) :
    floorForce M p d ≤ |force M Q| := by
  have hh := squared_gap hp ha.1 ha.2.1 ha.2.2 hm hf
  simp only [Prod.norm_def,max_le_iff,distances,norm_norm] at hd
  change factor M * (p^3/d^6) ≤ |factor M * ((((distances Q).2.2)^3)⁻¹-(((distances Q).1)^3)⁻¹)|
  rw [abs_mul,abs_of_pos (factor_pos M)]
  apply mul_le_mul_of_nonneg_left _ (factor_pos M).le
  rcases hh with hh|hh
  · exact (inverse_gap hp ha.1 ha.2.2 hd.1 hd.2.2 hh).trans (le_abs_self _)
  rw [abs_sub_comm]
  exact (inverse_gap hp ha.2.2 ha.1 hd.2.2 hd.1 hh).trans (le_abs_self _)

omit [InnerProductSpace ℝ E] in
theorem small_force (M : Masses) (hp : 0 < p)
    (ha : p ≤ (distances Q).1) (hc : p ≤ (distances Q).2.2) :
    |force M Q| ≤ factor M * (p^3)⁻¹ := by
  have h₁ := inv_anti₀ (pow_pos hp 3) (pow_le_pow_left₀ hp.le ha 3)
  have h₂ := inv_anti₀ (pow_pos hp 3) (pow_le_pow_left₀ hp.le hc 3)
  have h₃ := inv_pos.mpr (pow_pos (hp.trans_le ha) 3)
  have h₄ := inv_pos.mpr (pow_pos (hp.trans_le hc) 3)
  change |factor M * ((((distances Q).2.2)^3)⁻¹-(((distances Q).1)^3)⁻¹)| ≤ _
  rw [abs_mul,abs_of_pos (factor_pos M)]
  apply mul_le_mul_of_nonneg_left _ (factor_pos M).le
  apply abs_le.mpr
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

end ThreeBody.Release.Binary
