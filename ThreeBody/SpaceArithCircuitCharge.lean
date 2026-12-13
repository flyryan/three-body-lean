module

public import ThreeBody.SpaceArithCircuitTable

/-! # Counting scalar arithmetic in the same instruction sweep -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Arithmetic

namespace Circuit

variable {α β : Type} {A : Ops α} {B : Ops β} {f : α → β}

/-- First coordinate for scalar products, second for additions and
subtractions. Copies, literal construction and indexing are separate. -/
abbrev Charge := ℕ × ℕ

def kind : Instruction → Charge
  | .atom _ => (0,0)
  | .bin .times _ _ => (1,0)
  | .bin .plus _ _ | .bin .minus _ _ => (0,1)

def count (t : Tape) : Charge := t.foldl (fun q a => q + kind a) (0,0)

/-- A convolution at order n starts from zero and uses one product and
one addition for each of the n+1 terms. -/
def column (n : ℕ) (r : Charge) : Charge := (r.1*(n+1),r.1*(n+1) + r.2)

lemma column_add (n : ℕ) (r s : Charge) : column n (r+s) = column n r + column n s := by
  apply Prod.ext <;> simp only [column,Prod.fst_add,Prod.snd_add] <;> ring

lemma count_push (t : Tape) (a : Instruction) : count (t.push a) = count t + kind a := by
  rw [count,Array.foldl_push]
  rfl

/-- The charged evaluator records work beside each newly produced
scalar entry. Its arithmetic outputs are identical to the ordinary sweep. -/
def chargedSweep (A : Ops α) (P : Params α) (v : Coord → α) (n : ℕ)
    (old : History α) (t : Tape) : History α × Charge :=
  t.foldl (fun r a =>
    let h := r.1
    let x := a.step A P v n h
    (h.push ((old.getD h.size #[]).push x),r.2 + column n (kind a))) (#[],(0,0))

theorem chargedSweep_eq (A : Ops α) (P : Params α) (v : Coord → α) (n : ℕ)
    (old : History α) (t : Tape) :
    chargedSweep A P v n old t = (sweep A P v n old t,column n (count t)) := by
  induction t using tape_induct with
  | base => simp [chargedSweep,sweep,column,count]
  | step t a ih =>
    rw [chargedSweep,Array.foldl_push,← chargedSweep,ih,sweep_push,count_push,column_add]

def triangle (n : ℕ) := n*(n+1)/2

lemma triangle_two (n : ℕ) : 2*triangle n = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold triangle at *
    rw [show (n+1)*(n+1+1) = n*(n+1)+2*(n+1) by ring]
    omega

lemma triangle_step (n : ℕ) : triangle (n+1) = triangle n + (n+1) := by
  have h₁ := triangle_two (n+1)
  have h₂ := triangle_two n
  nlinarith only [h₁,h₂]

/-- The recurrence combines the field coefficient with the delayed row
using three vector scalings and one sum over all 26 coordinates. -/
def renewal : Charge := (3*26,26)

def operations (c : Plan) (n : ℕ) : Charge :=
  let r := count c.instructions
  (r.1 * triangle n + 78*n,r.1 * triangle n + (r.2+26)*n)

lemma operations_step (c : Plan) (n : ℕ) :
    operations c (n+1) = operations c n + column n (count c.instructions) + renewal := by
  apply Prod.ext <;> simp only [operations,column,renewal,Prod.fst_add,Prod.snd_add,triangle_step] <;>
    ring

end Circuit

end Arithmetic

end ThreeBody.Space
