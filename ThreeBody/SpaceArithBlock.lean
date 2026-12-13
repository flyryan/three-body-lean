module

public import ThreeBody.SpaceArithRow

/-! # Vector arithmetic on materialized coefficient rows -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Arithmetic

variable {α : Type} {A : Ops α} {Rel : α → ℝ → Prop}
  {P : Params α} {M : Masses} {e δ : ℝ} {x : Sphere} {v : Coord → α}

def zip3 (f : α → α → α) (p q : Triple α) : Triple α :=
  (zip4 f p.1 q.1,zip4 f p.2.1 q.2.1,zip4 f p.2.2 q.2.2)

def zipBlock (f : α → α → α) (p q : Block α) : Block α :=
  (zip3 f p.1 q.1,zip3 f p.2 q.2)

def Ops.scaleTriple (A : Ops α) (a : α) (p : Triple α) : Triple α :=
  (A.scale4 a p.1,A.scale4 a p.2.1,A.scale4 a p.2.2)

def Ops.scaleBlock (A : Ops α) (a : α) (p : Block α) : Block α :=
  (A.scaleTriple a p.1,A.scaleTriple a p.2)

def Ops.dotBlock (A : Ops α) (p q : Block α) : α :=
  let r := A.add (A.add (A.dot4 p.1.1 q.1.1) (A.dot4 p.1.2.1 q.1.2.1))
    (A.dot4 p.1.2.2 q.1.2.2)
  A.add (A.add (A.add r (A.dot4 p.2.1 q.2.1)) (A.dot4 p.2.2.1 q.2.2.1))
    (A.dot4 p.2.2.2 q.2.2.2)

def Ops.addRow (A : Ops α) (p q : Row α) : Row α :=
  (zipBlock A.add p.1 q.1,A.add p.2.1 q.2.1,A.add p.2.2 q.2.2)

def Ops.scaleRow (A : Ops α) (a : α) (p : Row α) : Row α :=
  (A.scaleBlock a p.1,A.mul a p.2.1,A.mul a p.2.2)

variable {p q : Triple α} {u w : Bodies U} {r s : Block α} {t l : Phase}
  {a : α} {b : ℝ} {f g : Row α} {y : Sphere}

lemma Models.scaleTriple (H : Models A Rel) (ha : Rel a b) (h : RelTriple Rel p u) :
    RelTriple Rel (A.scaleTriple a p) (b • u) :=
  ⟨H.scale4 ha h.one,H.scale4 ha h.two,H.scale4 ha h.three⟩

lemma Models.addTriple (H : Models A Rel) (h : RelTriple Rel p u) (k : RelTriple Rel q w) :
    RelTriple Rel (zip3 A.add p q) (u+w) :=
  ⟨H.add4 h.one k.one,H.add4 h.two k.two,H.add4 h.three k.three⟩

lemma Models.subTriple (H : Models A Rel) (h : RelTriple Rel p u) (k : RelTriple Rel q w) :
    RelTriple Rel (zip3 A.sub p q) (u-w) :=
  ⟨H.sub4 h.one k.one,H.sub4 h.two k.two,H.sub4 h.three k.three⟩

lemma Models.scaleBlock (H : Models A Rel) (ha : Rel a b) (h : RelBlock Rel r t) :
    RelBlock Rel (A.scaleBlock a r) (b • t) :=
  ⟨H.scaleTriple ha h.u,H.scaleTriple ha h.w⟩

lemma Models.subBlock (H : Models A Rel) (h : RelBlock Rel r t) (k : RelBlock Rel s l) :
    RelBlock Rel (zipBlock A.sub r s) (t-l) :=
  ⟨H.subTriple h.u k.u,H.subTriple h.w k.w⟩

lemma Models.dotBlock (H : Models A Rel) (h : RelBlock Rel r t) (k : RelBlock Rel s l) :
    Rel (A.dotBlock r s) (dot t l) := by
  have r₁ := H.add (H.add (H.dot4 h.u.one k.u.one) (H.dot4 h.u.two k.u.two))
    (H.dot4 h.u.three k.u.three)
  exact H.add (H.add (H.add r₁ (H.dot4 h.w.one k.w.one)) (H.dot4 h.w.two k.w.two))
    (H.dot4 h.w.three k.w.three)

lemma Models.addRow (H : Models A Rel) (h : RelRow Rel f x) (k : RelRow Rel g y) :
    RelRow Rel (A.addRow f g) (x+y) :=
  ⟨⟨H.addTriple h.p.u k.p.u,H.addTriple h.p.w k.p.w⟩,H.add h.time k.time,H.add h.height k.height⟩

lemma Models.scaleRow (H : Models A Rel) (ha : Rel a b) (h : RelRow Rel f x) :
    RelRow Rel (A.scaleRow a f) (b • x) :=
  ⟨H.scaleBlock ha h.p,H.mul ha h.time,H.mul ha h.height⟩

end Arithmetic

end ThreeBody.Space
