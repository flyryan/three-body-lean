module

public import ThreeBody.PlaneOpen
public import ThreeBody.BrakeChart
public import ThreeBody.LineCoordinates

/-! # The first-lineup map is an open embedding into the plane of collinear distance triples -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

open Topology
variable {h : ℝ} [CompleteSpace E]

def lineMap (X : Domain E M h) : lineSet :=
  ⟨firstMap X,by
    obtain ⟨T,q,v,H,_,_,hd⟩ := firstMap_spec X
    rw [← hd]
    exact line_mem H.line⟩

theorem lineMap_continuous (M : Masses) (h : ℝ) :
    Continuous (lineMap (E := E) (M := M) (h := h)) :=
  (firstMap_continuous M h).subtype_mk _

theorem lineMap_injective (M : Masses) (h : ℝ) :
    Function.Injective (lineMap (E := E) (M := M) (h := h)) :=
  fun _ _ he => firstMap_injective M h (congrArg Subtype.val he)

lemma encoded_open (A : Axes E) (M : Masses) (hh : 0 < h) :
    IsOpenMap (linePlane ∘ lineMap ∘ A.chart M hh) :=
  PlaneMap.plane_open
    (linePlane.continuous.comp ((lineMap_continuous M h).comp (A.chart_continuous M hh)))
    (linePlane.injective.comp ((lineMap_injective M h).comp (A.chart_injective M hh)))

theorem lineMap_open (M : Masses) (h : ℝ) :
    IsOpenMap (lineMap (E := E) (M := M) (h := h)) := by
  intro s hs
  rcases s.eq_empty_or_nonempty with rfl|⟨X,_⟩
  · rw [Set.image_empty];exact isOpen_empty
  obtain ⟨Q,hq,he,_⟩ := X.property
  obtain ⟨A⟩ := axes_of_triangle hq
  have hh : 0 < h := he ▸ Sundman.binding_pos M (Sundman.ordinary_triangle M hq)
  have ho : IsOpenMap (linePlane ∘ lineMap (E := E) (M := M) (h := h)) :=
    IsOpenMap.of_comp (A.chart_continuous M hh) (A.chart_onto M hh) (encoded_open A M hh)
  have ha := linePlane.continuous.isOpen_preimage _ (ho s hs)
  rwa [Set.image_comp,Set.preimage_image_eq _ linePlane.injective] at ha

theorem open_embedding (M : Masses) (h : ℝ) :
    IsOpenEmbedding (lineMap (E := E) (M := M) (h := h)) :=
  .of_continuous_injective_isOpenMap (lineMap_continuous M h) (lineMap_injective M h)
    (lineMap_open M h)

theorem first_embedding (M : Masses) (h : ℝ) :
    IsEmbedding (firstMap (E := E) (M := M) (h := h)) :=
  IsEmbedding.subtypeVal.comp (open_embedding (E := E) M h).toIsEmbedding

theorem inverse_continuous {ι : Type*} {l : Filter ι} {Y : ι → Domain E M h}
    {X : Domain E M h} (hl : Tendsto (fun i => firstMap (Y i)) l (𝓝 (firstMap X))) :
    Tendsto (fun i => (Y i).val) l (𝓝 X.val) :=
  (val_cont M h).continuousAt.tendsto.comp ((first_embedding M h).tendsto_nhds_iff.mpr hl)

end ThreeBody.Release
