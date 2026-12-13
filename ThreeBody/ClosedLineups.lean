module

public import ThreeBody.EdgeInverse

/-! # The closed first-lineup map and its actual frontier in the collinear plane -/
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

namespace Edge
open Metric Topology
variable {ι : Type*} {L : Filter ι} {s u : Triple} {X : Domain E M h}

variable [ProperSpace E] {A : Axes E}

open Hill

theorem proper_embedding (A : Axes E) (M : Masses) (hh : 0 < h) :
    IsClosedEmbedding (arrival A M hh) :=
  (finish_embedding A M hh).comp (forward A M hh).isClosedEmbedding

/-- The inverse is continuous even at lineups attained only in the limit. -/
def closedMap (A : Axes E) (M : Masses) (hh : 0 < h) :
    closure (releases E M h) ≃ₜ closure (possible E M h) :=
  (proper_embedding A M hh).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (extension A M hh).2.2.2)

theorem reverse_limit (A : Axes E) (hh : 0 < h) (x : closure (releases E M h))
    {f : ι → Domain E M h} (hf : Tendsto (fun i => firstMap (f i)) L
      (𝓝 (arrival A M hh x))) :
    Tendsto (fun i => (f i).val) L (𝓝 x.val) ∧
      Tendsto (fun i => horizon M (A.render (f i).val)) L (𝓝 (waitTime A M hh x)) := by
  have ht : Tendsto (fun i => embed (f i)) L (𝓝 x) :=
    (proper_embedding A M hh).toIsEmbedding.tendsto_nhds_iff.mpr
      (hf.congr fun i => (original A hh (f i)).1.symm)
  have hs := tendsto_subtype_rng.mp ht
  exact ⟨hs,(limit_record A hh x (f := f) hs).2⟩

/-- The target topology is the plane of collinear triples, including
binary collisions and the origin. It is not ambient three-space. -/
def outline (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (M : Masses) (h : ℝ) : Set Triple :=
  Subtype.val '' frontier (range (lineMap (E := E) (M := M) (h := h)))

theorem outline_eq (A : Axes E) (M : Masses) (hh : 0 < h) :
    outline E M h = closure (possible E M h) \ possible E M h := by
  have hx : Subtype.val '' range (lineMap (E := E) (M := M) (h := h)) = possible E M h := by
    rw [← range_comp]
    rfl
  have hs : closure (possible E M h) ⊆ lineSet := by
    rw [← finishes A M hh]
    rintro _ ⟨x,rfl⟩
    exact final_line x
  rw [outline,frontier,(open_embedding M h).isOpen_range.interior_eq,
    IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,hx]
  ext s
  constructor
  · rintro ⟨x,⟨ha,hb⟩,rfl⟩
    refine ⟨ha,?_⟩
    rintro ⟨X,he⟩
    exact hb ⟨X,Subtype.ext he⟩
  rintro ⟨ha,hb⟩
  refine ⟨⟨s,hs ha⟩,⟨ha,?_⟩,rfl⟩
  rintro ⟨X,he⟩
  exact hb ⟨X,congrArg Subtype.val he⟩

theorem frontier_release (A : Axes E) (hh : 0 < h) (x : closure (releases E M h)) :
    arrival A M hh x ∈ outline E M h ↔ lineup (A.render x.val) := by
  rw [outline_eq A M hh,added_iff]

end Edge

end ThreeBody.Release
