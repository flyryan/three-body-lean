module

public import ThreeBody.SpaceFlyoutIsometry
public import ThreeBody.SpatialSideIsolated
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # Matching arbitrary finite configurations by successive reflections -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Congruence

open scoped RealInnerProductSpace
open ThreeBody.Release hiding distances
open Sides
open Tidal.Ejection (Frame.send)
variable {M : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {R : E ≃ₗᵢ[ℝ] E} {x y z u v w : E} {t e : ℝ}

/-- Equal Gram matrices allow a single orthogonal map even when the vectors
are linearly dependent. Each new reflection fixes the previous images. -/
lemma finite_alignment {ι : Type} (X Y : ι → E) (h : ∀ i j, ⟪X i,X j⟫ = ⟪Y i,Y j⟫)
    (s : Finset ι) : ∃ R : E ≃ₗᵢ[ℝ] E, ∀ i ∈ s, R (X i) = Y i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨LinearIsometryEquiv.refl ℝ E,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨R,hr⟩ := ih
    let T := (Submodule.span ℝ ({R (X i)-Y i} : Set E))ᗮ
    refine ⟨R.trans T.reflection,?_⟩
    intro j hj
    change T.reflection (R (X j)) = Y j
    rcases Finset.mem_insert.mp hj with rfl|hh
    · have hm := h j j
      rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hm
      exact Submodule.reflection_sub ((R.norm_map _).trans
        ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hm))
    have he : T.reflection (R (X j)) = R (X j) := by
      apply Submodule.reflection_mem_subspace_eq_self
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      rw [inner_sub_right,R.inner_map_map,h,hr j hh,sub_self]
    exact he.trans (hr j hh)

theorem alignment {ι : Type} [Fintype ι] (X Y : ι → E)
    (h : ∀ i j, ⟪X i,X j⟫ = ⟪Y i,Y j⟫) : ∃ R : E ≃ₗᵢ[ℝ] E, ∀ i, R (X i) = Y i := by
  obtain ⟨R,hr⟩ := finite_alignment X Y h Finset.univ
  exact ⟨R,fun i => hr i (Finset.mem_univ _)⟩

end ThreeBody.Space.Congruence
