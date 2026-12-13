module

public import ThreeBody.ProjectLine

/-! # An acceleration bound proportional to the transverse displacement -/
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

def rateCap (M : Masses) (d : ℝ) := M.G * M.total * ((d^3)⁻¹ * 2)

lemma rateCap_pos (M : Masses) (hd : 0 < d) : 0 < rateCap M d := by
  have := M.grav
  have := M.total_pos
  unfold rateCap
  positivity

lemma project_force (M : Masses) (L : E →L[ℝ] E) (hd : 0 < d) (hb : 0 ≤ b)
    (hx : L (leftGap V) = 0) (hy : L (rightGap V) = 0)
    (hm : ‖projectAll L Q - projectAll L V‖ ≤ b) (hs : SeparatedBy d (distances Q)) :
    ‖projectAll L (M.accel Q)‖ ≤ rateCap M d * b := by
  obtain ⟨hu,hv,hw⟩ := gap_projection L hx hy hm
  let z := (d^3)⁻¹ * (2*b)
  have hz : 0 ≤ z := by unfold z;positivity
  have aux {x : E} (h : d ≤ ‖x‖) (u : ‖L x‖ ≤ 2*b) : ‖L (pull x)‖ ≤ z := by
    rw [pull,map_smul,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _))]
    exact mul_le_mul (inv_anti₀ (pow_pos hd 3) (pow_le_pow_left₀ hd.le h 3))
      u (norm_nonneg _) (by positivity)
  have h₁ := aux hs.1 hu
  have h₂ := aux hs.2.1 hv
  have h₃ := aux hs.2.2 hw
  unfold leftGap at h₁
  unfold rightGap at h₂
  have he : rateCap M d * b = M.G * (M.total * z) := by unfold rateCap z;ring
  rw [he]
  change ‖(L (M.accel Q).1,L (M.accel Q).2.1,L (M.accel Q).2.2)‖ ≤ _
  simp only [Masses.accel,map_smul,map_add,map_sub,map_neg,Prod.norm_def,max_le_iff,
    norm_smul,Real.norm_eq_abs,abs_of_pos M.grav]
  have ha := mul_le_mul_of_nonneg_left h₁ M.h₁.le
  have ha' := mul_le_mul_of_nonneg_left h₁ M.h₂.le
  have hb := mul_le_mul_of_nonneg_left h₂ M.h₂.le
  have hb' := mul_le_mul_of_nonneg_left h₂ M.h₃.le
  have hc := mul_le_mul_of_nonneg_left h₃ M.h₁.le
  have hc' := mul_le_mul_of_nonneg_left h₃ M.h₃.le
  refine ⟨mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) M.grav.le,
    mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) M.grav.le,
    mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) M.grav.le⟩
  all_goals simp only [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos M.h₁,abs_of_pos M.h₂,
    abs_of_pos M.h₃,Masses.total]
  · linarith only [ha',hc',mul_nonneg M.h₁.le hz]
  · linarith only [ha,hb',mul_nonneg M.h₂.le hz]
  · linarith only [hc,hb,mul_nonneg M.h₃.le hz]

end ThreeBody.Release
