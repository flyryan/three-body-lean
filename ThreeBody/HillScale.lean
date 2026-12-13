module

public import ThreeBody.HillClosure

/-! # The gap along each fixed shape of ordinary lineup -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

namespace Hill
variable {s z : Triple}

lemma scaled_positive (hs : positive s) (hr : 0 < r) : positive (r • s) :=
  ⟨mul_pos hr hs.1,mul_pos hr hs.2.1,mul_pos hr hs.2.2⟩

lemma scaled_line (hs : OnLine s) (r : ℝ) : OnLine (r • s) := by
  simp only [OnLine,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,← mul_add]
  exact hs.imp (congrArg (r*·)) (Or.imp (congrArg (r*·)) (congrArg (r*·)))

lemma potential_pos (M : Masses) (hs : positive s) : 0 < potential M s := by
  have := M.h₁
  have := M.h₂
  have := M.h₃
  have := M.grav
  obtain ⟨_,_,_⟩ := hs
  unfold potential
  positivity

lemma scaled_potential (M : Masses) (s : Triple) (r : ℝ) :
    potential M (r • s) = potential M s / r := by
  simp only [potential,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,div_eq_mul_inv,mul_inv]
  ring

lemma scaled_inertia (M : Masses) (s : Triple) (r : ℝ) :
    inertia M (r • s) = r^2 * inertia M s := by
  simp only [inertia,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma scaled_gain (M : Masses) (hh : 0 < h) (hs : positive s) (hr : 0 < r) (hw : r ≤ 1) :
    r^2*gain M h s ≤ gain M h (r • s) := by
  have hd : diameterCap M h ‖r • s‖ ≤ diameterCap M h ‖s‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact add_le_add_left (mul_le_of_le_one_left (norm_nonneg _) hw) _
  have hx := pullFloor_pos M (cap_pos M h hs)
  have h₁ := cap_pos M h (scaled_positive hs hr)
  have h₂ := minimumTime_pos M hh
  have hf : pullFloor M (diameterCap M h ‖s‖) ≤ pullFloor M (diameterCap M h ‖r • s‖) :=
    div_le_div_of_nonneg_left (mul_pos M.grav M.total_pos).le (pow_pos h₁ _)
      (pow_le_pow_left₀ h₁.le hd _)
  unfold gain
  rw [scaled_inertia,← mul_div_assoc,mul_left_comm]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (mul_pos hx h₂).le (mul_le_mul_of_nonneg_right hf h₂.le) 2)
    (mul_pos (pow_pos hr _) (inertia_pos M hs)).le) (by norm_num)

end Hill

end ThreeBody.Release
