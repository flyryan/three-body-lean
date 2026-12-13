module

public import ThreeBody.SpaceArithVector

/-! # Read each scalar once and keep all 26 entries assembled during arithmetic -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Arithmetic

abbrev Triple (α : Type) := Bodies (Quad α)
abbrev Block (α : Type) := Triple α × Triple α
abbrev Row (α : Type) := Block α × α × α

variable {α : Type} {A : Ops α} {Rel : α → ℝ → Prop}
  {P : Params α} {M : Masses} {e δ : ℝ} {x : Sphere} {v : Coord → α}

structure RelTriple (Rel : α → ℝ → Prop) (a : Triple α) (b : Bodies U) : Prop where
  one : Rel4 Rel a.1 b.1
  two : Rel4 Rel a.2.1 b.2.1
  three : Rel4 Rel a.2.2 b.2.2

structure RelBlock (Rel : α → ℝ → Prop) (a : Block α) (b : Phase) : Prop where
  u : RelTriple Rel a.1 b.1
  w : RelTriple Rel a.2 b.2

structure RelRow (Rel : α → ℝ → Prop) (a : Row α) (b : Sphere) : Prop where
  p : RelBlock Rel a.1 b.1
  time : Rel a.2.1 b.2.1
  height : Rel a.2.2 b.2.2

def input4 (v : Coord → α) (i : Fin 2) (j : Fin 3) : Quad α :=
  ⟨v (.inl (i,j,0)),v (.inl (i,j,1)),v (.inl (i,j,2)),v (.inl (i,j,3))⟩

def input3 (v : Coord → α) (i : Fin 2) : Triple α :=
  (input4 v i 0,input4 v i 1,input4 v i 2)

def input (v : Coord → α) : Row α :=
  ((input3 v 0,input3 v 1),v (.inr 0),v (.inr 1))

def Quad.read (p : Quad α) (k : Fin 4) : α :=
  if k = 0 then p.a else if k = 1 then p.b else if k = 2 then p.c else p.d

def select (a : Triple α) (j : Fin 3) : Quad α :=
  if j = 0 then a.1 else if j = 1 then a.2.1 else a.2.2

def output (a : Row α) : Coord → α
  | .inl (i,j,k) => (select (if i = 0 then a.1.1 else a.1.2) j).read k
  | .inr i => if i = 0 then a.2.1 else a.2.2

lemma Tracks.input4_spec (h : Tracks Rel v x) (i : Fin 2) (j : Fin 3) :
    Rel4 Rel (input4 v i j) (take x i j) :=
  ⟨h (.inl (i,j,0)),h (.inl (i,j,1)),h (.inl (i,j,2)),h (.inl (i,j,3))⟩

lemma Tracks.input_spec (h : Tracks Rel v x) : RelRow Rel (input v) x :=
  ⟨⟨⟨h.input4_spec 0 0,h.input4_spec 0 1,h.input4_spec 0 2⟩,
     ⟨h.input4_spec 1 0,h.input4_spec 1 1,h.input4_spec 1 2⟩⟩,h (.inr 0),h (.inr 1)⟩

lemma Rel4.read {p : Quad α} {u : U} (h : Rel4 Rel p u) (k : Fin 4) :
    Rel (p.read k) (u k) := by
  fin_cases k
  · exact h.a
  · exact h.b
  · exact h.c
  · exact h.d

lemma RelRow.output_spec {a : Row α} (h : RelRow Rel a x) : Tracks Rel (output a) x := by
  intro i
  rcases i with ⟨i,j,k⟩|i
  · fin_cases i <;> fin_cases j
    · exact h.p.u.one.read k
    · exact h.p.u.two.read k
    · exact h.p.u.three.read k
    · exact h.p.w.one.read k
    · exact h.p.w.two.read k
    · exact h.p.w.three.read k
  fin_cases i
  · exact h.time
  · exact h.height

end Arithmetic

end ThreeBody.Space
