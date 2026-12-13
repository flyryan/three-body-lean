module

public import ThreeBody.SpaceLinear

/-! # Regularity up to and across each binary -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {M : Masses} {p : Phase} {e a t k : ℝ} {z : ℝ → Phase}

attribute [local fun_prop] L_smooth Lt_smooth ContDiffAt.inner

lemma R_smooth (p : Phase) : ContDiffAt ℝ 1 R p := by
  unfold R r₁ r₂ r₃
  simp only [← real_inner_self_eq_norm_sq]
  fun_prop

lemma vol_smooth (p : Phase) : ContDiffAt ℝ 1 vol p := by
  unfold vol r₁ r₂ r₃
  simp only [← real_inner_self_eq_norm_sq]
  fun_prop

lemma X₁_smooth (M : Masses) (p : Phase) : ContDiffAt ℝ 1 (X₁ M) p := by
  unfold X₁ X D₁ r₂ r₃ b₂ b₃ B
  simp only [← real_inner_self_eq_norm_sq]
  fun_prop

lemma Y₁_smooth (M : Masses) (e : ℝ) (p : Phase) : ContDiffAt ℝ 1 (Y₁ M e) p := by
  unfold Y₁ Y A₁ D₁ r₂ r₃ d₂ d₃ b₂ b₃ B
  simp only [← real_inner_self_eq_norm_sq]
  fun_prop

lemma X₂_smooth (M : Masses) (p : Phase) : ContDiffAt ℝ 1 (X₂ M) p := by
  unfold X₂ X D₂ r₃ r₁ b₃ b₁ B
  simp only [← real_inner_self_eq_norm_sq]
  fun_prop

lemma Y₂_smooth (M : Masses) (e : ℝ) (p : Phase) : ContDiffAt ℝ 1 (Y₂ M e) p := by
  unfold Y₂ Y A₂ D₂ r₃ r₁ d₃ d₁ b₃ b₁ B
  simp only [← real_inner_self_eq_norm_sq]
  fun_prop

lemma X₃_smooth (M : Masses) (p : Phase) : ContDiffAt ℝ 1 (X₃ M) p := by
  unfold X₃ X D₃ r₁ r₂ b₁ b₂ B
  simp only [← real_inner_self_eq_norm_sq]
  fun_prop

lemma Y₃_smooth (M : Masses) (e : ℝ) (p : Phase) : ContDiffAt ℝ 1 (Y₃ M e) p := by
  unfold Y₃ Y A₃ D₃ r₁ r₂ d₁ d₂ b₁ b₂ B
  simp only [← real_inner_self_eq_norm_sq]
  fun_prop

lemma delta_smooth (M : Masses) (e : ℝ) (hp : 0 < R p) : ContDiffAt ℝ 1 (delta M e) p := by
  unfold delta
  refine ((R_smooth p).inv hp.ne').smul ?_
  unfold db B
  have x₁ := X₁_smooth M p
  have x₂ := X₂_smooth M p
  have x₃ := X₃_smooth M p
  have y₁ := Y₁_smooth M e p
  have y₂ := Y₂_smooth M e p
  have y₃ := Y₃_smooth M e p
  fun_prop

theorem field_smooth (M : Masses) (e : ℝ) (hp : 0 < R p) : ContDiffAt ℝ 1 (field M e) p := by
  have hd := delta_smooth M e hp
  have x₁ := X₁_smooth M p
  have x₂ := X₂_smooth M p
  have x₃ := X₃_smooth M p
  have y₁ := Y₁_smooth M e p
  have y₂ := Y₂_smooth M e p
  have y₃ := Y₃_smooth M e p
  unfold field
  fun_prop

lemma pos_smooth (M : Masses) (p : Phase) : ContDiffAt ℝ 1 (pos M) p := by
  unfold pos centered Masses.center Q
  fun_prop

theorem pos_continuous (M : Masses) : Continuous (pos M) :=
  continuous_iff_continuousAt.mpr fun p => (pos_smooth M p).continuousAt

end ThreeBody.Space
