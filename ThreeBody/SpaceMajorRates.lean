module

public import ThreeBody.SpaceMajorBase

/-! # Bounds on canonical rates and their common correction -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

section
variable {u w : Sphere → U} {a : Sphere → ℝ} {q : Sphere → E}
variable {b c : ℝ}

lemma Major.rateX (ha : Major 4 b a) (hq : Major 4 c q)
    (hu : Major 1 1 u) (hw : Major 1 1 w) :
    Major 5 (b/4 + c/2) (fun v => X (a v) (q v) (u v) (w v)) := by
  refine (((ha.divide 4).smul hw).add ((hu.cotangent hq).scale (1/2:ℝ))).mono ?_
  norm_num
  linarith

lemma Major.rateY (ha : Major 4 b a) (hq : Major 4 c q)
    (hu : Major 1 1 u) (hw : Major 1 1 w) :
    Major 5 (2*b + c/2) (fun v => Y (a v) (q v) (u v) (w v)) := by
  refine (((ha.left (-2)).smul hu).sub ((hw.cotangent hq).scale (1/2:ℝ))).mono ?_
  norm_num
  linarith

lemma Major.rateB {x y : Sphere → U} {K : ℝ}
    (hu : Major 1 1 u) (hw : Major 1 1 w) (hx : Major 5 b x) (hy : Major 5 c y)
    (h : b+c ≤ 2*K) :
    Major 6 K (fun v => db (u v) (w v) (x v) (y v)) := by
  refine ((hx.hopf hw).add (hu.hopf hy)).mono ?_
  linarith

end

def kick₁ (M : Masses) (e : ℝ) := α₁ M/2 + M.m₃⁻¹ + 2*(c₂ M+c₃ M+|e|)

lemma budget_X₁ (M : Masses) : Major 5 (α₁ M/2) (fun v : Sphere => X₁ M v.1) := by
  refine (((budget_r₂.left (α₁ M)).mul budget_r₃).rateX (budget_D₁ M)
    budget_phase.fst.fst budget_phase.snd.fst).mono ?_
  rw [abs_of_pos (weight₁_pos M)]
  exact le_of_eq (by ring)

lemma budget_Y₁ (M : Masses) (e : ℝ) :
    Major 5 (kick₁ M e) (fun v : Sphere => hY₁ M e v.2.2 v.1) := by
  refine ((budget_hA₁ M e).rateY (budget_D₁ M)
    budget_phase.fst.fst budget_phase.snd.fst).mono ?_
  unfold kick₁ α₁ α₂ α₃
  exact le_of_eq (by ring)

lemma budget_pair₁ (M : Masses) (e : ℝ) :
    α₁ M/2 + kick₁ M e ≤ 2 * fieldWeight M e := by
  unfold kick₁ α₁
  linarith only [weight_budget M e, strength₁_pos M, inv_pos.mpr M.h₁,
    inv_pos.mpr M.h₂, inv_pos.mpr M.h₃]


def kick₂ (M : Masses) (e : ℝ) := α₂ M/2 + M.m₁⁻¹ + 2*(c₃ M+c₁ M+|e|)

lemma budget_X₂ (M : Masses) : Major 5 (α₂ M/2) (fun v : Sphere => X₂ M v.1) := by
  refine (((budget_r₃.left (α₂ M)).mul budget_r₁).rateX (budget_D₂ M)
    budget_phase.fst.snd.fst budget_phase.snd.snd.fst).mono ?_
  rw [abs_of_pos (weight₂_pos M)]
  exact le_of_eq (by ring)

lemma budget_Y₂ (M : Masses) (e : ℝ) :
    Major 5 (kick₂ M e) (fun v : Sphere => hY₂ M e v.2.2 v.1) := by
  refine ((budget_hA₂ M e).rateY (budget_D₂ M)
    budget_phase.fst.snd.fst budget_phase.snd.snd.fst).mono ?_
  unfold kick₂ α₁ α₂ α₃
  exact le_of_eq (by ring)

lemma budget_pair₂ (M : Masses) (e : ℝ) :
    α₂ M/2 + kick₂ M e ≤ 2 * fieldWeight M e := by
  unfold kick₂ α₂
  linarith only [weight_budget M e, strength₂_pos M, inv_pos.mpr M.h₁,
    inv_pos.mpr M.h₂, inv_pos.mpr M.h₃]


def kick₃ (M : Masses) (e : ℝ) := α₃ M/2 + M.m₂⁻¹ + 2*(c₁ M+c₂ M+|e|)

lemma budget_X₃ (M : Masses) : Major 5 (α₃ M/2) (fun v : Sphere => X₃ M v.1) := by
  refine (((budget_r₁.left (α₃ M)).mul budget_r₂).rateX (budget_D₃ M)
    budget_phase.fst.snd.snd budget_phase.snd.snd.snd).mono ?_
  rw [abs_of_pos (weight₃_pos M)]
  exact le_of_eq (by ring)

lemma budget_Y₃ (M : Masses) (e : ℝ) :
    Major 5 (kick₃ M e) (fun v : Sphere => hY₃ M e v.2.2 v.1) := by
  refine ((budget_hA₃ M e).rateY (budget_D₃ M)
    budget_phase.fst.snd.snd budget_phase.snd.snd.snd).mono ?_
  unfold kick₃ α₁ α₂ α₃
  exact le_of_eq (by ring)

lemma budget_pair₃ (M : Masses) (e : ℝ) :
    α₃ M/2 + kick₃ M e ≤ 2 * fieldWeight M e := by
  unfold kick₃ α₃
  linarith only [weight_budget M e, strength₃_pos M, inv_pos.mpr M.h₁,
    inv_pos.mpr M.h₂, inv_pos.mpr M.h₃]

lemma budget_shift (M : Masses) (e : ℝ) :
    Major 6 (3 * fieldWeight M e) (fun v : Sphere => numerator M e v.2.2 v.1) := by
  have b₁ := budget_phase.fst.fst.rateB budget_phase.snd.fst
    (budget_X₁ M) (budget_Y₁ M e) (budget_pair₁ M e)
  have b₂ := budget_phase.fst.snd.fst.rateB budget_phase.snd.snd.fst
    (budget_X₂ M) (budget_Y₂ M e) (budget_pair₂ M e)
  have b₃ := budget_phase.fst.snd.snd.rateB budget_phase.snd.snd.snd
    (budget_X₃ M) (budget_Y₃ M e) (budget_pair₃ M e)
  exact ((b₁.add b₂).add b₃).mono (le_of_eq (by ring))

end ThreeBody.Space
