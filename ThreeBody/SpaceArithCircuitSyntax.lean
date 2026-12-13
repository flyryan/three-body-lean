module

public import ThreeBody.SpaceArithTable

/-! # A finite straight-line language for the 26-coordinate field -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Arithmetic

namespace Circuit

inductive Op where
  | plus
  | minus
  | times
  deriving DecidableEq, Hashable

inductive Atom where
  | lit (q : ℚ)
  | param (i : Fin 8)
  | coord (i : Coord)
  deriving DecidableEq

instance : Hashable Atom where
  hash
    | .lit q => mixHash 1 (hash q)
    | .param i => mixHash 2 (hash i)
    | .coord (.inl (i,j,k)) => mixHash 3 (hash (12*i.val + 4*j.val + k.val))
    | .coord (.inr i) => mixHash 4 (hash i)

inductive Formula where
  | atom (a : Atom)
  | bin (op : Op) (p q : Formula)
  deriving DecidableEq, Hashable

/-- Two references to already computed quantities replace two subtrees. -/
inductive Instruction where
  | atom (a : Atom)
  | bin (op : Op) (p q : ℕ)

variable {α β : Type} {A : Ops α} {B : Ops β} {f : α → β}

def paramAt (P : Params α) : Fin 8 → α
  | 0 => P.inv₁
  | 1 => P.inv₂
  | 2 => P.inv₃
  | 3 => P.c₁
  | 4 => P.c₂
  | 5 => P.c₃
  | 6 => P.energy
  | 7 => P.delta

def Atom.eval (A : Ops α) (P : Params α) (v : Coord → α) : Atom → α
  | .lit q => A.literal q
  | .param i => paramAt P i
  | .coord i => v i

def Op.act (A : Ops α) : Op → α → α → α
  | .plus => A.add
  | .minus => A.sub
  | .times => A.mul

def Formula.eval (A : Ops α) (P : Params α) (v : Coord → α) : Formula → α
  | .atom a => a.eval A P v
  | .bin op p q => op.act A (p.eval A P v) (q.eval A P v)

def symbolic : Ops Formula :=
  ⟨fun q => .atom (.lit q),.bin .plus,.bin .minus,.bin .times⟩

def symbols : Params Formula :=
  let p := fun i => Formula.atom (.param i)
  ⟨p 0,p 1,p 2,p 3,p 4,p 5,p 6,p 7⟩

def variableAt (i : Coord) : Formula := .atom (.coord i)

def formulas : Row Formula := vectorField symbolic symbols (input variableAt)

def target (i : Coord) := output formulas i

lemma eval_morphism (A : Ops α) (P : Params α) (v : Coord → α) :
    Morphism symbolic A (Formula.eval A P v) :=
  ⟨fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem target_spec (A : Ops α) (P : Params α) (v : Coord → α) (i : Coord) :
    (target i).eval A P v = field A P v i :=
  (eval_morphism A P v).field symbols variableAt i

lemma symbolic_atom (a : Atom) : a.eval symbolic symbols variableAt = .atom a := by
  cases a with
  | param i => fin_cases i <;> rfl
  | _ => rfl

lemma symbolic_bin (op : Op) (p q : Formula) : op.act symbolic p q = .bin op p q := by
  cases op <;> rfl

end Circuit

end Arithmetic

end ThreeBody.Space
