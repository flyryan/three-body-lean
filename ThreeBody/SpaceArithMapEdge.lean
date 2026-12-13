module

public import ThreeBody.SpaceArithMap

/-! # Arithmetic evaluation commutes with the cyclic stencil -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Arithmetic

variable {α β : Type} {A : Ops α} {B : Ops β} {f : α → β}

lemma Morphism.forward (H : Morphism A B f) (p q : Quad α) :
    mapTri f (A.forward p q) = B.forward (mapQuad f p) (mapQuad f q) := by
  simp only [mapTri,mapQuad,Ops.forward,H.mul,H.add,H.sub,H.neg]

lemma Morphism.transpose (H : Morphism A B f) (p : Quad α) (q : Tri α) :
    mapQuad f (A.transpose p q) = B.transpose (mapQuad f p) (mapTri f q) := by
  simp only [mapTri,mapQuad,Ops.transpose,H.mul,H.add,H.sub]

lemma Morphism.halfMap (H : Morphism A B f) (p q : Quad α) :
    mapTri f (A.halfMap p q) = B.halfMap (mapQuad f p) (mapQuad f q) := by
  rw [Ops.halfMap,H.scale3,H.forward,H.literal]
  rfl

lemma Morphism.flux (H : Morphism A B f) (p q u w : Quad α) :
    mapTri f (A.flux p q u w) =
      B.flux (mapQuad f p) (mapQuad f q) (mapQuad f u) (mapQuad f w) := by
  rw [Ops.flux,H.plus3,H.halfMap,H.halfMap]
  rfl

lemma Morphism.edge (H : Morphism A B f) (i j c h : α) (p q : Quad α) :
    mapEdge f (A.edge i j c h p q) =
      B.edge (f i) (f j) (f c) (f h) (mapQuad f p) (mapQuad f q) := by
  simp only [Ops.edge,mapEdge,H.dot4,H.add,H.mul,H.sub,H.literal,H.halfMap]

lemma Morphism.change (H : Morphism A B f) (i j k e : α) (p q : Edge α) (u w : Quad α) :
    mapChange f (A.change i j k e p q u w) =
      B.change (f i) (f j) (f k) (f e) (mapEdge f p) (mapEdge f q) (mapQuad f u) (mapQuad f w) := by
  simp only [Ops.change,mapChange,mapEdge,H.flux,H.add4,H.sub4,H.scale4,H.transpose,H.plus3,
    H.scale3,H.dot3,H.mul,H.add,H.sub,H.literal,H.neg]

lemma Morphism.radius (H : Morphism A B f) (i j c h : α) (p q : Quad α) :
    f (A.edge i j c h p q).radius =
      (B.edge (f i) (f j) (f c) (f h) (mapQuad f p) (mapQuad f q)).radius :=
  congrArg Edge.radius (H.edge i j c h p q)

lemma Morphism.stencil (H : Morphism A B f) (P : Params α) (a : Row α) :
    mapStencil f (stencil A P a) = stencil B (mapParams f P) (mapRow f a) := by
  simp only [Arithmetic.stencil,mapStencil,H.change,H.edge,H.add,H.mul,H.radius]
  rfl

end Arithmetic

end ThreeBody.Space
