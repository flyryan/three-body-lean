module

public import ThreeBody.SpaceArithVector

/-! # The Hopf bilinear products encoded with scalar primitives -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Arithmetic

variable {α : Type} {A : Ops α} {Rel : α → ℝ → Prop}
  {P : Params α} {M : Masses} {e δ : ℝ} {x : Sphere} {v : Coord → α}

def Ops.forward (A : Ops α) (p q : Quad α) : Tri α :=
  ⟨A.add (A.add (A.add (A.mul p.c q.a) (A.mul p.d q.b)) (A.mul p.a q.c)) (A.mul p.b q.d),
   A.sub (A.add (A.add (A.mul (A.neg p.d) q.a) (A.mul p.c q.b)) (A.mul p.b q.c)) (A.mul p.a q.d),
   A.sub (A.sub (A.add (A.mul p.a q.a) (A.mul p.b q.b)) (A.mul p.c q.c)) (A.mul p.d q.d)⟩

def Ops.transpose (A : Ops α) (p : Quad α) (r : Tri α) : Quad α :=
  ⟨A.add (A.sub (A.mul p.c r.x) (A.mul p.d r.y)) (A.mul p.a r.z),
   A.add (A.add (A.mul p.d r.x) (A.mul p.c r.y)) (A.mul p.b r.z),
   A.sub (A.add (A.mul p.a r.x) (A.mul p.b r.y)) (A.mul p.c r.z),
   A.sub (A.sub (A.mul p.b r.x) (A.mul p.a r.y)) (A.mul p.d r.z)⟩

def Ops.halfMap (A : Ops α) (p q : Quad α) : Tri α :=
  A.scale3 (A.literal (1/2)) (A.forward p q)

def Ops.flux (A : Ops α) (p q s t : Quad α) : Tri α :=
  A.plus3 (A.halfMap s q) (A.halfMap p t)

variable {p q s t : Quad α} {r : Tri α} {u w x₁ y₁ : U} {y : E}

lemma Models.forward (H : Models A Rel) (h : Rel4 Rel p u) (k : Rel4 Rel q w) :
    Rel3 Rel (A.forward p q) (L u w) :=
  ⟨H.add (H.add (H.add (H.mul h.c k.a) (H.mul h.d k.b)) (H.mul h.a k.c)) (H.mul h.b k.d),
   H.sub (H.add (H.add (H.mul (H.neg h.d) k.a) (H.mul h.c k.b)) (H.mul h.b k.c)) (H.mul h.a k.d),
   H.sub (H.sub (H.add (H.mul h.a k.a) (H.mul h.b k.b)) (H.mul h.c k.c)) (H.mul h.d k.d)⟩

lemma Models.transpose (H : Models A Rel) (h : Rel4 Rel p u) (k : Rel3 Rel r y) :
    Rel4 Rel (A.transpose p r) (Lt u y) :=
  ⟨H.add (H.sub (H.mul h.c k.x) (H.mul h.d k.y)) (H.mul h.a k.z),
   H.add (H.add (H.mul h.d k.x) (H.mul h.c k.y)) (H.mul h.b k.z),
   H.sub (H.add (H.mul h.a k.x) (H.mul h.b k.y)) (H.mul h.c k.z),
   H.sub (H.sub (H.mul h.b k.x) (H.mul h.a k.y)) (H.mul h.d k.z)⟩

lemma Models.halfMap (H : Models A Rel) (h : Rel4 Rel p u) (k : Rel4 Rel q w) :
    Rel3 Rel (A.halfMap p q) (B u w) :=
  H.scale3 H.half (H.forward h k)

lemma Models.flux (H : Models A Rel) (h : Rel4 Rel p u) (k : Rel4 Rel q w)
    (h₁ : Rel4 Rel s x₁) (k₁ : Rel4 Rel t y₁) :
    Rel3 Rel (A.flux p q s t) (db u w x₁ y₁) :=
  H.plus3 (H.halfMap h₁ k) (H.halfMap h k₁)

end Arithmetic

end ThreeBody.Space
