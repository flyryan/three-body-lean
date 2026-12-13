module

public import ThreeBody.SpaceSmooth
public import ThreeBody.SpaceClifford

/-! # The three radii and the velocity of every noncolliding body -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {M : Masses} {p : Phase} {e a t k : ℝ} {z : ℝ → Phase}

lemma r₁_nonneg (p : Phase) : 0 ≤ r₁ p := sq_nonneg _

lemma r₁_eq (p : Phase) : r₁ p = 0 ↔ p.1.1 = 0 := by simp [r₁]

lemma r₁_continuous : Continuous r₁ := by unfold r₁; fun_prop

lemma r₂_nonneg (p : Phase) : 0 ≤ r₂ p := sq_nonneg _

lemma r₂_eq (p : Phase) : r₂ p = 0 ↔ p.1.2.1 = 0 := by simp [r₂]

lemma r₂_continuous : Continuous r₂ := by unfold r₂; fun_prop

lemma r₃_nonneg (p : Phase) : 0 ≤ r₃ p := sq_nonneg _

lemma r₃_eq (p : Phase) : r₃ p = 0 ↔ p.1.2.2 = 0 := by simp [r₃]

lemma r₃_continuous : Continuous r₃ := by unfold r₃; fun_prop

theorem vol_pos (p : Phase) : 0 < vol p ↔ 0 < r₁ p ∧ 0 < r₂ p ∧ 0 < r₃ p := by
  have h₁ := r₁_nonneg p
  have h₂ := r₂_nonneg p
  have h₃ := r₃_nonneg p
  unfold vol
  refine ⟨fun h => ⟨h₁.lt_of_ne ?_,h₂.lt_of_ne ?_,h₃.lt_of_ne ?_⟩,
    fun ⟨a,b,c⟩ => mul_pos (mul_pos a b) c⟩
  all_goals
    intro he
    simp [← he] at h

lemma R_pos (hv : 0 < vol p) : 0 < R p := by
  obtain ⟨h₁,h₂,h₃⟩ := (vol_pos p).mp hv
  unfold R
  positivity

lemma B_continuous {F : Type*} [TopologicalSpace F] {f g : F → U}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => B (f x) (g x)) := by
  have h : Continuous (fun x => L (f x) (g x)) :=
    (Lmap.continuous.comp hf).clm_apply hg
  exact h.const_smul (1/2:ℝ)

lemma b₁_continuous : Continuous b₁ := B_continuous (by fun_prop) (by fun_prop)

lemma P₁_continuous (h : 0 < r₁ p) : ContinuousAt P₁ p :=
  (r₁_continuous.continuousAt.inv₀ h.ne').smul b₁_continuous.continuousAt

lemma b₁_eq (p : Phase) : b₁ p = r₁ p • P₁ p := (B_recover _ _).symm

lemma b₂_continuous : Continuous b₂ := B_continuous (by fun_prop) (by fun_prop)

lemma P₂_continuous (h : 0 < r₂ p) : ContinuousAt P₂ p :=
  (r₂_continuous.continuousAt.inv₀ h.ne').smul b₂_continuous.continuousAt

lemma b₂_eq (p : Phase) : b₂ p = r₂ p • P₂ p := (B_recover _ _).symm

lemma b₃_continuous : Continuous b₃ := B_continuous (by fun_prop) (by fun_prop)

lemma P₃_continuous (h : 0 < r₃ p) : ContinuousAt P₃ p :=
  (r₃_continuous.continuousAt.inv₀ h.ne').smul b₃_continuous.continuousAt

lemma b₃_eq (p : Phase) : b₃ p = r₃ p • P₃ p := (B_recover _ _).symm

lemma vel₁_continuous (M : Masses) (h₃ : 0 < r₃ p) (h₁ : 0 < r₁ p) :
    ContinuousAt (fun x => (vel M x).1) p :=
  ((P₃_continuous h₃).sub (P₁_continuous h₁)).const_smul M.m₁⁻¹

lemma vel₂_continuous (M : Masses) (h₁ : 0 < r₁ p) (h₂ : 0 < r₂ p) :
    ContinuousAt (fun x => (vel M x).2.1) p :=
  ((P₁_continuous h₁).sub (P₂_continuous h₂)).const_smul M.m₂⁻¹

lemma vel₃_continuous (M : Masses) (h₂ : 0 < r₂ p) (h₃ : 0 < r₃ p) :
    ContinuousAt (fun x => (vel M x).2.2) p :=
  ((P₂_continuous h₂).sub (P₃_continuous h₃)).const_smul M.m₃⁻¹

theorem vel_continuous (M : Masses) (hv : 0 < vol p) : ContinuousAt (vel M) p := by
  obtain ⟨h₁,h₂,h₃⟩ := (vol_pos p).mp hv
  exact (vel₁_continuous M h₃ h₁).prodMk_nhds
    ((vel₂_continuous M h₁ h₂).prodMk_nhds (vel₃_continuous M h₂ h₃))

lemma Valid.weighted (H : Valid M e p) :
    r₁ p • P₁ p + r₂ p • P₂ p + r₃ p • P₃ p = 0 := by
  rw [← b₁_eq,← b₂_eq,← b₃_eq]
  exact H.balanced

end ThreeBody.Space
