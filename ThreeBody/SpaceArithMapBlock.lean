module

public import ThreeBody.SpaceArithMap

/-! # Pointwise mapping of assembled blocks of 26 coordinates -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Arithmetic

variable {α β : Type} {A : Ops α} {B : Ops β} {f : α → β}

lemma Morphism.addTriple (H : Morphism A B f) (p q : Triple α) :
    mapTriple f (zip3 A.add p q) = zip3 B.add (mapTriple f p) (mapTriple f q) := by
  simp only [mapTriple,zip3,H.add4]

lemma Morphism.subTriple (H : Morphism A B f) (p q : Triple α) :
    mapTriple f (zip3 A.sub p q) = zip3 B.sub (mapTriple f p) (mapTriple f q) := by
  simp only [mapTriple,zip3,H.sub4]

lemma Morphism.scaleTriple (H : Morphism A B f) (a : α) (p : Triple α) :
    mapTriple f (A.scaleTriple a p) = B.scaleTriple (f a) (mapTriple f p) := by
  simp only [mapTriple,Ops.scaleTriple,H.scale4]

lemma Morphism.addBlock (H : Morphism A B f) (p q : Block α) :
    mapBlock f (zipBlock A.add p q) = zipBlock B.add (mapBlock f p) (mapBlock f q) := by
  simp only [mapBlock,zipBlock,H.addTriple]

lemma Morphism.subBlock (H : Morphism A B f) (p q : Block α) :
    mapBlock f (zipBlock A.sub p q) = zipBlock B.sub (mapBlock f p) (mapBlock f q) := by
  simp only [mapBlock,zipBlock,H.subTriple]

lemma Morphism.scaleBlock (H : Morphism A B f) (a : α) (p : Block α) :
    mapBlock f (A.scaleBlock a p) = B.scaleBlock (f a) (mapBlock f p) := by
  simp only [mapBlock,Ops.scaleBlock,H.scaleTriple]

lemma Morphism.dotBlock (H : Morphism A B f) (p q : Block α) :
    f (A.dotBlock p q) = B.dotBlock (mapBlock f p) (mapBlock f q) := by
  simp only [Ops.dotBlock,H.add,H.dot4]
  rfl

lemma Morphism.scaleRow (H : Morphism A B f) (a : α) (p : Row α) :
    mapRow f (A.scaleRow a p) = B.scaleRow (f a) (mapRow f p) := by
  simp only [mapRow,Ops.scaleRow,H.scaleBlock,H.mul]

lemma Morphism.addRow (H : Morphism A B f) (p q : Row α) :
    mapRow f (A.addRow p q) = B.addRow (mapRow f p) (mapRow f q) := by
  simp only [mapRow,Ops.addRow,H.addBlock,H.add]

end Arithmetic

end ThreeBody.Space
