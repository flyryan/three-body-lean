module

public import ThreeBody.SliceClosed

/-! # All triangle shapes occur at each prescribed positive size after adjoining the stationary cases -/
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

namespace Slice
open Metric Topology
variable {I J e : ℝ} {X Y : Domain E M h} {s z : Triple}

namespace Family
variable (P : Family E M h)

open Hill
variable [ProperSpace E]

theorem shape_onto (A : Axes E) (hh : 0 < h) (hi : 0 < I) :
    Function.Surjective (P.shape hh I) := by
  let W := range (P.shape hh I)
  have hw : IsClopen W := ⟨P.shape_closed hh hi,(P.shape_open A hh I).isOpen_range⟩
  have ho : A.chart M hh Axes.equiParam ∈ active M h I E := by
    change inertia M (firstMap (A.chart M hh Axes.equiParam)) < I
    rw [origin_hit A M hh]
    simpa [inertia] using hi
  let X := P.shape hh I ⟨_,ho⟩
  obtain ⟨z,he⟩ := A.chart_onto M hh X
  have hz : z ∈ A.chart M hh ⁻¹' W := by
    rw [mem_preimage,he]
    exact ⟨⟨_,ho⟩,rfl⟩
  have hf : (univ : Set ℂ) ⊆ A.chart M hh ⁻¹' W :=
    isPreconnected_univ.subset_isClopen (hw.preimage (A.chart_continuous M hh))
      ⟨z,mem_univ _,hz⟩
  intro Y
  obtain ⟨w,rfl⟩ := A.chart_onto M hh Y
  exact hf (mem_univ w)

theorem shape_embedding (A : Axes E) (hh : 0 < h) (I : ℝ) :
    IsOpenEmbedding (P.shape hh I) :=
  .of_continuous_injective_isOpenMap (P.shape_cont hh I) (P.shape_injective hh I)
    (P.shape_open A hh I)

def homeo (A : Axes E) (hh : 0 < h) (hi : 0 < I) : active M h I E ≃ₜ Domain E M h :=
  (P.shape_embedding A hh I).toIsEmbedding.toHomeomorphOfSurjective (P.shape_onto A hh hi)

include P in
theorem select_segment (A : Axes E) (hh : 0 < h) (hi : 0 < I)
    (Y : Domain E M h) (hy : I < inertia M Y.val) :
    ∃ X : Domain E M h, ∃ t, SegmentTo M h X (target I Y) t := by
  obtain ⟨X,hx⟩ := P.shape_onto A hh hi Y
  rw [← hx] at hy ⊢
  have hz := (P.shape_iff hh I X).mp hy
  have he : target I (P.shape hh I X) = P.atLevel hh I X.val := (P.shape_moving hh I X hz).2
  rw [he]
  exact ⟨X.val,_,P.segment hh X.property hz⟩

end Family

end Slice

end ThreeBody.Release
