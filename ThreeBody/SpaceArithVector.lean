module

public import ThreeBody.SpaceArithData

/-! # Packed vector primitives for the real three- and four-dimensional blocks -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Arithmetic

structure Tri (α : Type) where
  x : α
  y : α
  z : α

structure Quad (α : Type) where
  a : α
  b : α
  c : α
  d : α

variable {α : Type} {A : Ops α} {Rel : α → ℝ → Prop}
  {P : Params α} {M : Masses} {e δ : ℝ} {x : Sphere} {v : Coord → α}

structure Rel3 (Rel : α → ℝ → Prop) (p : Tri α) (u : E) : Prop where
  x : Rel p.x (u 0)
  y : Rel p.y (u 1)
  z : Rel p.z (u 2)

structure Rel4 (Rel : α → ℝ → Prop) (p : Quad α) (u : U) : Prop where
  a : Rel p.a (u 0)
  b : Rel p.b (u 1)
  c : Rel p.c (u 2)
  d : Rel p.d (u 3)

def zip4 (f : α → α → α) (p q : Quad α) : Quad α :=
  ⟨f p.a q.a,f p.b q.b,f p.c q.c,f p.d q.d⟩

def Ops.scale4 (A : Ops α) (a : α) (p : Quad α) : Quad α :=
  ⟨A.mul a p.a,A.mul a p.b,A.mul a p.c,A.mul a p.d⟩

def Ops.scale3 (A : Ops α) (a : α) (p : Tri α) : Tri α :=
  ⟨A.mul a p.x,A.mul a p.y,A.mul a p.z⟩

def Ops.plus3 (A : Ops α) (p q : Tri α) : Tri α :=
  ⟨A.add p.x q.x,A.add p.y q.y,A.add p.z q.z⟩

def Ops.dot4 (A : Ops α) (p q : Quad α) : α :=
  A.add (A.add (A.add (A.mul p.a q.a) (A.mul p.b q.b)) (A.mul p.c q.c)) (A.mul p.d q.d)

def Ops.dot3 (A : Ops α) (p q : Tri α) : α :=
  A.add (A.add (A.mul p.x q.x) (A.mul p.y q.y)) (A.mul p.z q.z)

variable {p q : Quad α} {r s : Tri α} {u w : U} {y z : E} {a : α} {b : ℝ}

lemma Models.scale4 (H : Models A Rel) (ha : Rel a b) (h : Rel4 Rel p u) :
    Rel4 Rel (A.scale4 a p) (b • u) :=
  ⟨H.mul ha h.a,H.mul ha h.b,H.mul ha h.c,H.mul ha h.d⟩

lemma Models.add4 (H : Models A Rel) (h : Rel4 Rel p u) (k : Rel4 Rel q w) :
    Rel4 Rel (zip4 A.add p q) (u+w) :=
  ⟨H.add h.a k.a,H.add h.b k.b,H.add h.c k.c,H.add h.d k.d⟩

lemma Models.sub4 (H : Models A Rel) (h : Rel4 Rel p u) (k : Rel4 Rel q w) :
    Rel4 Rel (zip4 A.sub p q) (u-w) :=
  ⟨H.sub h.a k.a,H.sub h.b k.b,H.sub h.c k.c,H.sub h.d k.d⟩

lemma Models.scale3 (H : Models A Rel) (ha : Rel a b) (h : Rel3 Rel r y) :
    Rel3 Rel (A.scale3 a r) (b • y) :=
  ⟨H.mul ha h.x,H.mul ha h.y,H.mul ha h.z⟩

lemma Models.plus3 (H : Models A Rel) (h : Rel3 Rel r y) (k : Rel3 Rel s z) :
    Rel3 Rel (A.plus3 r s) (y+z) :=
  ⟨H.add h.x k.x,H.add h.y k.y,H.add h.z k.z⟩

lemma Models.dot4 (H : Models A Rel) (h : Rel4 Rel p u) (k : Rel4 Rel q w) :
    Rel (A.dot4 p q) ⟪u,w⟫ := by
  rw [Space.dot4]
  exact H.add (H.add (H.add (H.mul h.a k.a) (H.mul h.b k.b)) (H.mul h.c k.c)) (H.mul h.d k.d)

lemma Models.dot3 (H : Models A Rel) (h : Rel3 Rel r y) (k : Rel3 Rel s z) :
    Rel (A.dot3 r s) ⟪y,z⟫ := by
  rw [Space.dot3]
  exact H.add (H.add (H.mul h.x k.x) (H.mul h.y k.y)) (H.mul h.z k.z)

lemma Models.norm4 (H : Models A Rel) (h : Rel4 Rel p u) :
    Rel (A.dot4 p p) (‖u‖^2) := by
  rw [← real_inner_self_eq_norm_sq]
  exact H.dot4 h h

end Arithmetic

end ThreeBody.Space
