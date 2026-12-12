module

public import ThreeBody.Variation
public import ThreeBody.Continuation
public import ThreeBody.Shapes

/-! # Reflecting the path before an alignment preserves minimality -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Variational
open Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {x y v g : ℝ → E} {A B : ℝ → ℝ} {c δ T K L : ℝ} {p q : E}

def independent (x y : E) := 0 < ‖x‖^2*‖y‖^2-⟪x,y⟫^2

lemma independent.size (h : independent p q) : 0 < ‖p‖^2+‖q‖^2 := by
  by_cases he : p = 0
  · simp [independent,he] at h
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr he)) (sq_nonneg _)

lemma dependent_line {x y : E} (h : ¬independent x y) :
    ∃ u, x ∈ (ℝ ∙ u) ∧ y ∈ (ℝ ∙ u) := by
  by_cases he : x = 0
  · exact ⟨y,by simp [he],mem_span_singleton_self _⟩
  refine ⟨x,mem_span_singleton_self x,mem_span_singleton.mpr ?_⟩
  have hx := norm_pos_iff.mpr he
  let a := ⟪x,y⟫/‖x‖^2
  have hh : ‖a • x-y‖^2 ≤ 0 := by
    rw [norm_sub_sq_real,real_inner_smul_left,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    unfold a
    field_simp
    unfold independent at h
    linarith only [not_lt.mp h]
  exact ⟨a,sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm hh (sq_nonneg _))))⟩

lemma rank_transfer {x y : E} (hp : independent p q)
    (h : ∀ R : E ≃ₗᵢ[ℝ] E, R x = x → R y = y → R p = p ∧ R q = q) :
    independent x y := by
  by_contra hn
  obtain ⟨u,hx,hy⟩ := dependent_line hn
  obtain ⟨a,b⟩ := h (ℝ ∙ u).reflection (reflection_mem_subspace_eq_self hx)
    (reflection_mem_subspace_eq_self hy)
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp ((reflection_eq_self_iff _).mp a)
  obtain ⟨s,rfl⟩ := mem_span_singleton.mp ((reflection_eq_self_iff _).mp b)
  simp only [independent,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq] at hp
  linarith only [hp]

def mirror (R : E ≃ₗᵢ[ℝ] E) (c : ℝ) (x : ℝ → E) (t : ℝ) :=
  if t < c then R (x t) else x t

lemma iso_deriv (R : E ≃ₗᵢ[ℝ] E) {t : ℝ} {u : E} (hx : HasDerivAt x u t) :
    HasDerivAt (fun s => R (x s)) (R u) t := by
  exact R.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hx

variable {R : E ≃ₗᵢ[ℝ] E}

lemma mirror_cont (hx : Continuous x) (hr : R (x c) = x c) : Continuous (mirror R c x) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t c with h|h|h
  · apply (R.continuous.comp hx).continuousAt.congr
    filter_upwards [gt_mem_nhds h] with s hs
    exact (ite_eq_left hs).symm
  · subst t
    apply splice_at _ hx.continuousAt
    have hh : Tendsto (fun t => R (x t)) (𝓝[<] c) (𝓝 (R (x c))) :=
      (R.continuous.comp hx).continuousAt.continuousWithinAt.tendsto
    rwa [hr] at hh
  apply hx.continuousAt.congr
  filter_upwards [lt_mem_nhds h] with s hs
  exact (ite_eq_right (not_lt_of_ge (le_of_lt hs))).symm

lemma Test.mirror_kinetic (H : Test p x v g A) (hc : c ∈ inside) (hr : R (x c) = x c) :
    Kinetic p (mirror R c x) (A 1) := by
  have h : Certificate (mirror R c x) A c := by
    refine ⟨(mirror_cont H.xc hr).continuousOn,H.ac.continuousOn,?_⟩
    intro t ht hn
    rcases hn.lt_or_gt with he|he
    · refine ⟨R (v t),?_,by rw [R.norm_map]; exact H.da _ ht⟩
      apply (iso_deriv R (H.dx t ht)).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds he] with s hs
      exact ite_eq_left hs
    refine ⟨v t,?_,H.da t ht⟩
    apply (H.dx t ht).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds he] with s hs
    exact ite_eq_right (not_lt_of_ge (le_of_lt hs))
  exact h.kinetic (by simp [mirror,hc.1,H.start])
    (by simp [mirror,not_lt_of_ge hc.2.le,H.finish]) H.zero

lemma soft_iso (R : E ≃ₗᵢ[ℝ] E) (x y : E) (δ : ℝ) :
    equal.soft δ (R x) (R y) = equal.soft δ x y := by
  simp only [Euler.soft,Euler.distSq,Euler.sep,← map_smul,← map_add,R.norm_map]

lemma matrix_iso (R : E ≃ₗᵢ[ℝ] E) (x y : E) (δ k : ℝ) :
    equal.matrix δ k (R x) (R y) = equal.matrix δ k x y := by
  simp only [Euler.matrix,Euler.weight,Euler.distSq,Euler.sep,← map_smul,← map_add,R.norm_map]

lemma potential_mirror (R : E ≃ₗᵢ[ℝ] E) (x y : ℝ → E) (c δ : ℝ) :
    potential δ (mirror R c x) (mirror R c y) = potential δ x y := by
  apply intervalIntegral.integral_congr
  intro t _
  by_cases ht : t < c <;> simp only [mirror,ht,ite_true,ite_false,soft_iso]

def rotate (R : E ≃ₗᵢ[ℝ] E) (P : Path E) : Path E :=
  ⟨fun t => R (P.x t),fun t => R (P.y t),fun t => R (P.v t),fun t => R (P.w t)⟩

lemma rotate_solution {P : Path E} {t k : ℝ} (h : Dynamics equal δ k P t) (hδ : 0 < δ)
    (R : E ≃ₗᵢ[ℝ] E) : Dynamics equal δ k (rotate R P) t := by
  refine ⟨equal.positive_dist hδ _ _,iso_deriv R h.dx,iso_deriv R h.dy,?_,?_⟩
  · simpa only [rotate,matrix_iso,Form.X,map_neg,map_add,map_smul] using iso_deriv R h.dv
  · simpa only [rotate,matrix_iso,Form.Y,map_neg,map_add,map_smul] using iso_deriv R h.dw

end Variational

end ThreeBody
