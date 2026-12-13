module

public import ThreeBody.SpaceArithCircuitSyntax

/-! # A read-only execution trace of a finite arithmetic program -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Arithmetic

namespace Circuit

variable {α β : Type} {A : Ops α} {B : Ops β} {f : α → β}

abbrev Tape := Array Instruction

def read (A : Ops α) (r : Array α) (i : ℕ) : α := r.getD i (A.literal 0)

def Instruction.value (A : Ops α) (P : Params α) (v : Coord → α) (r : Array α) :
    Instruction → α
  | .atom a => a.eval A P v
  | .bin op i j => op.act A (read A r i) (read A r j)

def run (A : Ops α) (P : Params α) (v : Coord → α) (t : Tape) : Array α :=
  t.foldl (fun r ins => r.push (ins.value A P v r)) #[]

def resolve (t : Tape) : Array Formula := run symbolic symbols variableAt t

def address (t : Tape) (i : ℕ) : Formula := read symbolic (resolve t) i

lemma tape_induct {prop : Tape → Prop} (base : prop #[])
    (step : ∀ t a, prop t → prop (t.push a)) (t : Tape) : prop t := by
  cases t with
  | mk xs =>
    induction xs using List.reverseRecOn with
    | nil => exact base
    | append_singleton xs a ih =>
      have he : (Array.mk xs).push a = Array.mk (xs ++ [a]) := by
        apply Array.ext'
        rw [Array.toList_push]
      rw [← he]
      exact step _ a ih

lemma run_push (A : Ops α) (P : Params α) (v : Coord → α) (t : Tape) (a : Instruction) :
    run A P v (t.push a) = (run A P v t).push (a.value A P v (run A P v t)) := by
  rw [run,Array.foldl_push]
  rfl

lemma run_size (A : Ops α) (P : Params α) (v : Coord → α) (t : Tape) :
    (run A P v t).size = t.size := by
  induction t using tape_induct with
  | base => rfl
  | step t a ih => rw [run_push,Array.size_push,Array.size_push,ih]

lemma address_push (t : Tape) (a : Instruction) (i : ℕ) :
    address (t.push a) i =
      if i = t.size then a.value symbolic symbols variableAt (resolve t) else address t i := by
  simp only [address,resolve,read,run_push,Array.getD_eq_getD_getElem?,
    Array.getElem?_push,run_size]
  split <;> rfl

lemma eval_read (A : Ops α) (P : Params α) (v : Coord → α)
    (r : Array Formula) (i : ℕ) :
    (read symbolic r i).eval A P v = read A (r.map (Formula.eval A P v)) i :=
  mapped_getD (Formula.eval A P v) r i (symbolic.literal 0)

lemma eval_value (A : Ops α) (P : Params α) (v : Coord → α)
    (r : Array Formula) (a : Instruction) :
    (a.value symbolic symbols variableAt r).eval A P v =
      a.value A P v (r.map (Formula.eval A P v)) := by
  cases a with
  | atom a => rw [Instruction.value,symbolic_atom]; rfl
  | bin op i j =>
    rw [Instruction.value,symbolic_bin,Formula.eval,eval_read,eval_read]
    rfl

lemma eval_run (A : Ops α) (P : Params α) (v : Coord → α) (t : Tape) :
    (resolve t).map (Formula.eval A P v) = run A P v t := by
  unfold resolve
  induction t using tape_induct with
  | base => exact Array.map_empty
  | step t a ih => rw [run_push,Array.map_push,eval_value,ih,run_push]

theorem eval_address (A : Ops α) (P : Params α) (v : Coord → α) (t : Tape) (i : ℕ) :
    (address t i).eval A P v = read A (run A P v t) i := by
  rw [address,eval_read,eval_run]

end Circuit

end Arithmetic

end ThreeBody.Space
