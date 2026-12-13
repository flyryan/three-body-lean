module

public import ThreeBody.SpaceArithField

/-! # Evaluation maps for the scalar, vector and parameter records -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Arithmetic

/-- A change of scalar representation that commutes with the four
primitive operations. The scalar types need no algebraic instances. -/
structure Morphism {α β : Type} (A : Ops α) (B : Ops β) (f : α → β) : Prop where
  literal : ∀ q, f (A.literal q) = B.literal q
  add : ∀ a b, f (A.add a b) = B.add (f a) (f b)
  sub : ∀ a b, f (A.sub a b) = B.sub (f a) (f b)
  mul : ∀ a b, f (A.mul a b) = B.mul (f a) (f b)

variable {α β : Type} {A : Ops α} {B : Ops β} {f : α → β}

def mapParams (f : α → β) (P : Params α) : Params β :=
  ⟨f P.inv₁,f P.inv₂,f P.inv₃,f P.c₁,f P.c₂,f P.c₃,f P.energy,f P.delta⟩

def mapTri (f : α → β) (p : Tri α) : Tri β := ⟨f p.x,f p.y,f p.z⟩

def mapQuad (f : α → β) (p : Quad α) : Quad β := ⟨f p.a,f p.b,f p.c,f p.d⟩

def mapTriple (f : α → β) (p : Triple α) : Triple β :=
  (mapQuad f p.1,mapQuad f p.2.1,mapQuad f p.2.2)

def mapBlock (f : α → β) (p : Block α) : Block β :=
  (mapTriple f p.1,mapTriple f p.2)

def mapRow (f : α → β) (p : Row α) : Row β :=
  (mapBlock f p.1,f p.2.1,f p.2.2)

def mapEdge (f : α → β) (p : Edge α) : Edge β :=
  ⟨f p.radius,mapTri f p.covector,f p.diagonal⟩

def mapChange (f : α → β) (p : Change α) : Change β :=
  ⟨mapQuad f p.velocity,mapQuad f p.force,mapTri f p.flux⟩

def mapStencil (f : α → β) (p : Stencil α) : Stencil β :=
  ⟨mapChange f p.first,mapChange f p.second,mapChange f p.third,f p.r,f p.l⟩

lemma map_input (f : α → β) (v : Coord → α) : mapRow f (input v) = input (f ∘ v) :=
  rfl

lemma map_output (f : α → β) (p : Row α) (i : Coord) :
    f (output p i) = output (mapRow f p) i := by
  rcases i with ⟨i,j,k⟩|i
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  fin_cases i <;> rfl

lemma Morphism.neg (H : Morphism A B f) (a : α) :
    f (A.neg a) = B.neg (f a) := by
  simp only [Ops.neg,H.sub,H.literal]

lemma Morphism.add4 (H : Morphism A B f) (p q : Quad α) :
    mapQuad f (zip4 A.add p q) = zip4 B.add (mapQuad f p) (mapQuad f q) := by
  simp only [mapQuad,zip4,H.add]

lemma Morphism.sub4 (H : Morphism A B f) (p q : Quad α) :
    mapQuad f (zip4 A.sub p q) = zip4 B.sub (mapQuad f p) (mapQuad f q) := by
  simp only [mapQuad,zip4,H.sub]

lemma Morphism.scale4 (H : Morphism A B f) (a : α) (p : Quad α) :
    mapQuad f (A.scale4 a p) = B.scale4 (f a) (mapQuad f p) := by
  simp only [mapQuad,Ops.scale4,H.mul]

lemma Morphism.scale3 (H : Morphism A B f) (a : α) (p : Tri α) :
    mapTri f (A.scale3 a p) = B.scale3 (f a) (mapTri f p) := by
  simp only [mapTri,Ops.scale3,H.mul]

lemma Morphism.plus3 (H : Morphism A B f) (p q : Tri α) :
    mapTri f (A.plus3 p q) = B.plus3 (mapTri f p) (mapTri f q) := by
  simp only [mapTri,Ops.plus3,H.add]

lemma Morphism.dot4 (H : Morphism A B f) (p q : Quad α) :
    f (A.dot4 p q) = B.dot4 (mapQuad f p) (mapQuad f q) := by
  simp only [mapQuad,Ops.dot4,H.mul,H.add]

lemma Morphism.dot3 (H : Morphism A B f) (p q : Tri α) :
    f (A.dot3 p q) = B.dot3 (mapTri f p) (mapTri f q) := by
  simp only [mapTri,Ops.dot3,H.mul,H.add]

end Arithmetic

end ThreeBody.Space
