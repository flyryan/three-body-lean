module

public import ThreeBody.SpaceArithCircuitOrder
public import ThreeBody.SpaceArithCircuitPlan

/-! # Independent bottom-up verification of a proposed instruction array -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Arithmetic

namespace Circuit

structure Verified (t : Tape) where
  form : Formula
  slot : Option ℕ
  sound : ∀ k, slot = some k → address t k = form

def verifyAtom (t : Tape) (d : Index) (a : Atom) : Verified t where
  form := .atom a
  slot := lookup t d (.atom a)
  sound _ h := lookup_spec h

def verifyOp (t : Tape) (d : Index) (op : Op) (p q : Verified t) : Verified t where
  form := .bin op p.form q.form
  slot := match p.slot,q.slot with
    | some i,some j => lookup t d (.bin op i j)
    | _,_ => none
  sound k h := by
    split at h
    · rename_i i j hi hj
      rw [lookup_spec h,nameOf,p.sound i hi,q.sound j hj]
    contradiction

def verifyOps (t : Tape) (d : Index) : Ops (Verified t) :=
  ⟨fun a => verifyAtom t d (.lit a),verifyOp t d .plus,verifyOp t d .minus,verifyOp t d .times⟩

def verifyParams (t : Tape) (d : Index) : Params (Verified t) :=
  let p := fun i => verifyAtom t d (.param i)
  ⟨p 0,p 1,p 2,p 3,p 4,p 5,p 6,p 7⟩

def verifyAt (t : Tape) (d : Index) (i : Coord) : Verified t :=
  verifyAtom t d (.coord i)

def verified (t : Tape) (d : Index) : Row (Verified t) :=
  vectorField (verifyOps t d) (verifyParams t d) (input (verifyAt t d))

lemma verify_morphism (t : Tape) (d : Index) :
    Morphism (verifyOps t d) symbolic Verified.form :=
  ⟨fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

lemma verify_sound (t : Tape) (d : Index) (i : Coord) :
    (output (verified t d) i).form = target i :=
  (verify_morphism t d).field (verifyParams t d) (verifyAt t d) i

/-- A concrete plan can be returned only if every final slot is present.
Logical soundness does not depend on how the candidate or index arose. -/
def certify (t : Tape) (d : Index) : Option Plan :=
  let out := verified t d
  if h : coordinates.all (fun i => (output out i).slot.isSome) = true then
    some { instructions := t
           result := mapRow (fun x => x.slot.getD 0) out
           realizes := by
             intro i
             have h₁ := List.all_eq_true.mp h i (enumerated i)
             obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp h₁
             rw [← map_output (fun x : Verified t => x.slot.getD 0),hk,Option.getD_some,
               (output out i).sound k hk]
             exact verify_sound t d i }
  else none

end Circuit

end Arithmetic

end ThreeBody.Space
