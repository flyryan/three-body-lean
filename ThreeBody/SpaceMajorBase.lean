module

public import ThreeBody.SpaceMajorOps

/-! # Mass and energy weights for the first four homogeneous degrees -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

/-- Explicit coefficient budget in the coordinates of the
given input. It changes when different numerical units are used. -/
def fieldWeight (M : Masses) (e : ℝ) :=
  max 1 (M.m₁⁻¹ + M.m₂⁻¹ + M.m₃⁻¹ + c₁ M + c₂ M + c₃ M + |e|)

lemma weight_ge (M : Masses) (e : ℝ) : 1 ≤ fieldWeight M e := le_max_left _ _

lemma fieldWeight_pos (M : Masses) (e : ℝ) : 0 < fieldWeight M e :=
  zero_lt_one.trans_le (weight_ge _ _)

lemma weight_budget (M : Masses) (e : ℝ) :
    M.m₁⁻¹ + M.m₂⁻¹ + M.m₃⁻¹ + c₁ M + c₂ M + c₃ M + |e| ≤ fieldWeight M e :=
  le_max_right _ _

lemma budget_phase : Major 1 1 (fun v : Sphere => v.1) := (Major.identity Sphere).fst
lemma budget_time : Major 1 1 (fun v : Sphere => v.2.1) := (Major.identity Sphere).snd.fst
lemma budget_height : Major 1 1 (fun v : Sphere => v.2.2) := (Major.identity Sphere).snd.snd

lemma strength₁_pos (M : Masses) : 0 < c₁ M :=
  mul_pos (mul_pos M.grav M.h₁) M.h₂

lemma weight₁_pos (M : Masses) : 0 < α₁ M :=
  add_pos (inv_pos.mpr M.h₁) (inv_pos.mpr M.h₂)

lemma budget_r₁ : Major 2 1 (fun v : Sphere => r₁ v.1) :=
  budget_phase.fst.fst.normSq.mono (by norm_num)

lemma budget_b₁ : Major 2 (1/2) (fun v : Sphere => b₁ v.1) :=
  (budget_phase.fst.fst.hopf budget_phase.snd.fst).mono (by norm_num)

lemma budget_hd₁ (M : Masses) :
    Major 2 (α₁ M/8 + c₁ M) (fun v : Sphere => hd₁ M v.2.2 v.1) := by
  refine (((budget_phase.snd.fst.normSq.left (α₁ M)).divide 8).sub
    (budget_height.square.right (c₁ M))).mono ?_
  rw [abs_of_pos (weight₁_pos M),abs_of_pos (strength₁_pos M)]
  norm_num


lemma strength₂_pos (M : Masses) : 0 < c₂ M :=
  mul_pos (mul_pos M.grav M.h₂) M.h₃

lemma weight₂_pos (M : Masses) : 0 < α₂ M :=
  add_pos (inv_pos.mpr M.h₂) (inv_pos.mpr M.h₃)

lemma budget_r₂ : Major 2 1 (fun v : Sphere => r₂ v.1) :=
  budget_phase.fst.snd.fst.normSq.mono (by norm_num)

lemma budget_b₂ : Major 2 (1/2) (fun v : Sphere => b₂ v.1) :=
  (budget_phase.fst.snd.fst.hopf budget_phase.snd.snd.fst).mono (by norm_num)

lemma budget_hd₂ (M : Masses) :
    Major 2 (α₂ M/8 + c₂ M) (fun v : Sphere => hd₂ M v.2.2 v.1) := by
  refine (((budget_phase.snd.snd.fst.normSq.left (α₂ M)).divide 8).sub
    (budget_height.square.right (c₂ M))).mono ?_
  rw [abs_of_pos (weight₂_pos M),abs_of_pos (strength₂_pos M)]
  norm_num


lemma strength₃_pos (M : Masses) : 0 < c₃ M :=
  mul_pos (mul_pos M.grav M.h₃) M.h₁

lemma weight₃_pos (M : Masses) : 0 < α₃ M :=
  add_pos (inv_pos.mpr M.h₃) (inv_pos.mpr M.h₁)

lemma budget_r₃ : Major 2 1 (fun v : Sphere => r₃ v.1) :=
  budget_phase.fst.snd.snd.normSq.mono (by norm_num)

lemma budget_b₃ : Major 2 (1/2) (fun v : Sphere => b₃ v.1) :=
  (budget_phase.fst.snd.snd.hopf budget_phase.snd.snd.snd).mono (by norm_num)

lemma budget_hd₃ (M : Masses) :
    Major 2 (α₃ M/8 + c₃ M) (fun v : Sphere => hd₃ M v.2.2 v.1) := by
  refine (((budget_phase.snd.snd.snd.normSq.left (α₃ M)).divide 8).sub
    (budget_height.square.right (c₃ M))).mono ?_
  rw [abs_of_pos (weight₃_pos M),abs_of_pos (strength₃_pos M)]
  norm_num

lemma budget_R : Major 2 3 (fun v : Sphere => R v.1) :=
  ((budget_r₁.add budget_r₂).add budget_r₃).mono (by norm_num)

lemma budget_vol : Major 6 1 (fun v : Sphere => vol v.1) :=
  ((budget_r₁.mul budget_r₂).mul budget_r₃).mono (by norm_num)

lemma budget_D₁ (M : Masses) : Major 4 (α₁ M/2) (fun v : Sphere => D₁ M v.1) := by
  refine (((budget_r₃.left (-M.m₂⁻¹)).smul budget_b₂).add
    ((budget_r₂.left (-M.m₁⁻¹)).smul budget_b₃)).mono ?_
  rw [abs_neg,abs_neg,abs_of_pos (inv_pos.mpr M.h₁),abs_of_pos (inv_pos.mpr M.h₂),α₁]
  exact le_of_eq (by ring)

lemma budget_hA₁ (M : Masses) (e : ℝ) :
    Major 4 (α₂ M/8 + c₂ M + (α₃ M/8 + c₃ M) + M.m₃⁻¹/4 + |e|)
      (fun v : Sphere => hA₁ M e v.2.2 v.1) := by
  refine ((((budget_r₃.mul (budget_hd₂ M)).add (budget_r₂.mul (budget_hd₃ M))).sub
    ((budget_b₂.inner budget_b₃).left M.m₃⁻¹)).sub
    ((budget_r₂.left e).mul budget_r₃)).mono ?_
  rw [abs_of_pos (inv_pos.mpr M.h₃)]
  exact le_of_eq (by ring)


lemma budget_D₂ (M : Masses) : Major 4 (α₂ M/2) (fun v : Sphere => D₂ M v.1) := by
  refine (((budget_r₁.left (-M.m₃⁻¹)).smul budget_b₃).add
    ((budget_r₃.left (-M.m₂⁻¹)).smul budget_b₁)).mono ?_
  rw [abs_neg,abs_neg,abs_of_pos (inv_pos.mpr M.h₂),abs_of_pos (inv_pos.mpr M.h₃),α₂]
  exact le_of_eq (by ring)

lemma budget_hA₂ (M : Masses) (e : ℝ) :
    Major 4 (α₃ M/8 + c₃ M + (α₁ M/8 + c₁ M) + M.m₁⁻¹/4 + |e|)
      (fun v : Sphere => hA₂ M e v.2.2 v.1) := by
  refine ((((budget_r₁.mul (budget_hd₃ M)).add (budget_r₃.mul (budget_hd₁ M))).sub
    ((budget_b₃.inner budget_b₁).left M.m₁⁻¹)).sub
    ((budget_r₃.left e).mul budget_r₁)).mono ?_
  rw [abs_of_pos (inv_pos.mpr M.h₁)]
  exact le_of_eq (by ring)


lemma budget_D₃ (M : Masses) : Major 4 (α₃ M/2) (fun v : Sphere => D₃ M v.1) := by
  refine (((budget_r₂.left (-M.m₁⁻¹)).smul budget_b₁).add
    ((budget_r₁.left (-M.m₃⁻¹)).smul budget_b₂)).mono ?_
  rw [abs_neg,abs_neg,abs_of_pos (inv_pos.mpr M.h₃),abs_of_pos (inv_pos.mpr M.h₁),α₃]
  exact le_of_eq (by ring)

lemma budget_hA₃ (M : Masses) (e : ℝ) :
    Major 4 (α₁ M/8 + c₁ M + (α₂ M/8 + c₂ M) + M.m₂⁻¹/4 + |e|)
      (fun v : Sphere => hA₃ M e v.2.2 v.1) := by
  refine ((((budget_r₂.mul (budget_hd₁ M)).add (budget_r₁.mul (budget_hd₂ M))).sub
    ((budget_b₁.inner budget_b₂).left M.m₂⁻¹)).sub
    ((budget_r₁.left e).mul budget_r₂)).mono ?_
  rw [abs_of_pos (inv_pos.mpr M.h₂)]
  exact le_of_eq (by ring)

end ThreeBody.Space
