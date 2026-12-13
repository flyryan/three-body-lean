module

public import ThreeBody.SpaceArithMapEdge
public import ThreeBody.SpaceArithMapBlock

/-! # Evaluating a stream and forming the field commute exactly -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Arithmetic

variable {α β : Type} {A : Ops α} {B : Ops β} {f : α → β}

lemma Morphism.correct (H : Morphism A B f) (r : α) (q : Tri α) (u y : Quad α) :
    mapQuad f (A.correct r q u y) =
      B.correct (f r) (mapTri f q) (mapQuad f u) (mapQuad f y) := by
  simp only [Ops.correct,H.sub4,H.scale4,H.literal,H.transpose]

lemma Morphism.adjust (H : Morphism A B f) (v : Row α) (S : Stencil α) :
    mapBlock f (adjust A v S) = adjust B (mapRow f v) (mapStencil f S) := by
  simp only [Arithmetic.adjust,H.scaleBlock]
  simp only [mapBlock,H.scaleTriple]
  simp only [mapTriple,H.correct,H.plus3]
  rfl

lemma Morphism.frame_left (H : Morphism A B f) (P : Params α) (v : Row α) :
    mapBlock f (frame A P v).1 = (frame B (mapParams f P) (mapRow f v)).1 := by
  simp only [frame,H.adjust,H.stencil]

lemma Morphism.frame_right (H : Morphism A B f) (P : Params α) (v : Row α) :
    f (frame A P v).2 = (frame B (mapParams f P) (mapRow f v)).2 :=
  congrArg Stencil.l (H.stencil P v)

theorem Morphism.vectorField (H : Morphism A B f) (P : Params α) (v : Row α) :
    mapRow f (vectorField A P v) = vectorField B (mapParams f P) (mapRow f v) := by
  simp only [Arithmetic.vectorField,mapRow,H.subBlock,H.scaleBlock,H.add,H.sub,H.mul,
    H.neg,H.dotBlock,H.frame_left,H.frame_right]

theorem Morphism.field (H : Morphism A B f) (P : Params α) (v : Coord → α) (i : Coord) :
    f (field A P v i) = field B (mapParams f P) (f ∘ v) i := by
  rw [Arithmetic.field,map_output f,H.vectorField,map_input f]
  rfl

end Arithmetic

end ThreeBody.Space
