module

public import ThreeBody.FirstContact
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # Recovering a triangle from its labelled distances up to a rigid motion -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

open Submodule

def placeAt (R : E ≃ₗᵢ[ℝ] E) (a : E) (Q : Bodies E) : Bodies E :=
  (R Q.1+a,R Q.2.1+a,R Q.2.2+a)

lemma place_left (R : E ≃ₗᵢ[ℝ] E) (a : E) (Q : Bodies E) :
    leftGap (placeAt R a Q) = R (leftGap Q) := by simp [leftGap,placeAt]

lemma place_right (R : E ≃ₗᵢ[ℝ] E) (a : E) (Q : Bodies E) :
    rightGap (placeAt R a Q) = R (rightGap Q) := by simp [rightGap,placeAt]

theorem place_distances (R : E ≃ₗᵢ[ℝ] E) (a : E) (Q : Bodies E) :
    SameDistances (placeAt R a Q) Q := by
  rw [SameDistances,place_left,place_right,R.norm_map,R.norm_map]
  exact ⟨rfl,rfl,by simp only [placeAt,add_sub_add_right_eq_sub,← map_sub,R.norm_map]⟩

theorem place_rank (R : E ≃ₗᵢ[ℝ] E) (a : E) (Q : Bodies E) :
    triangle (placeAt R a Q) ↔ triangle Q := by
  rw [triangle,Variational.independent,place_left,place_right,R.norm_map,R.norm_map,
    LinearIsometryEquiv.inner_map_map]
  rfl

theorem SameDistances.rotation (h : SameDistances Q V) :
    ∃ R : E ≃ₗᵢ[ℝ] E, R (leftGap Q) = leftGap V ∧ R (rightGap Q) = rightGap V := by
  let U := (ℝ ∙ (leftGap Q - leftGap V))ᗮ.reflection
  have hu : U (leftGap Q) = leftGap V := reflection_sub h.1
  let W := (ℝ ∙ (U (rightGap Q) - rightGap V))ᗮ.reflection
  have hw : W (U (rightGap Q)) = rightGap V := reflection_sub
    ((U.norm_map _).trans h.2.1)
  refine ⟨U.trans W,?_,hw⟩
  change W (U (leftGap Q)) = leftGap V
  rw [hu]
  apply reflection_mem_subspace_eq_self
  rw [mem_orthogonal_singleton_iff_inner_left]
  have hh : ⟪leftGap Q,rightGap Q⟫ = ⟪leftGap V,rightGap V⟫ := congrArg Form.b h.gram
  have hp : ⟪leftGap V,U (rightGap Q)⟫ = ⟪leftGap V,rightGap V⟫ := by
    calc
      _ = ⟪U (leftGap Q),U (rightGap Q)⟫ := by rw [hu]
      _ = _ := (U.inner_map_map _ _).trans hh
  rw [inner_sub_right,hp,sub_self]

theorem SameDistances.placement (h : SameDistances Q V) :
    ∃ (R : E ≃ₗᵢ[ℝ] E) (a : E), placeAt R a Q = V := by
  obtain ⟨R,hl,hr⟩ := h.rotation
  unfold leftGap at hl
  unfold rightGap at hr
  rw [map_sub] at hl hr
  refine ⟨R,V.1-R Q.1,?_⟩
  unfold placeAt
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only;abel
  · dsimp only
    rw [show R Q.2.1 = V.2.1-V.1+R Q.1 from sub_eq_iff_eq_add.mp hl]
    abel
  dsimp only
  rw [show R Q.2.2 = V.2.2-V.2.1+R Q.2.1 from sub_eq_iff_eq_add.mp hr,
    show R Q.2.1 = V.2.1-V.1+R Q.1 from sub_eq_iff_eq_add.mp hl]
  abel

end ThreeBody.Release
