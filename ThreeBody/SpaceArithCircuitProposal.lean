module

public import ThreeBody.SpaceArithCircuitVerify

/-! # Fast compilation with a separately checked instruction proposal -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Arithmetic

namespace Circuit

/-- A proposed program may be wrong or incomplete. Neither the digest nor
any part of this acceleration is assumed to be collision-free. -/
structure Proposal where
  instructions : Tape := #[]
  names : Std.HashMap UInt64 ℕ := ∅
  positions : Index := ∅

def Proposal.write (p : Proposal) (key : UInt64) (a : Instruction) : Proposal :=
  ⟨p.instructions.push a, p.names.insert key p.instructions.size,
    p.positions.insert a p.instructions.size⟩

structure Fragment where
  key : UInt64
  collect : Proposal → Proposal

def leaf (a : Atom) : Fragment :=
  let k := mixHash 17 (hash a)
  ⟨k,fun p => if p.names.contains k then p else p.write k (.atom a)⟩

def join (o : Op) (l r : Fragment) : Fragment :=
  let k := mixHash (mixHash (mixHash 29 (hash o)) l.key) r.key
  ⟨k,fun p =>
    if p.names.contains k then p else
    let q := r.collect (l.collect p)
    q.write k (.bin o (q.names.getD l.key 0) (q.names.getD r.key 0))⟩

def proposedOps : Ops Fragment :=
  ⟨fun q => leaf (.lit q),join .plus,join .minus,join .times⟩

def proposedParams : Params Fragment :=
  let p := fun i => leaf (.param i)
  ⟨p 0,p 1,p 2,p 3,p 4,p 5,p 6,p 7⟩

def proposal : Proposal :=
  let out := vectorField proposedOps proposedParams (input (fun i => leaf (.coord i)))
  coordinates.foldl (fun p i => (output out i).collect p) {}

/-- Validation recomputes the field over verified slots and checks
both references of every arithmetic operation against the actual tape. -/
def prepared? : Option Plan :=
  let p := proposal
  certify p.instructions p.positions

/-- The complete structural compiler remains available as a fallback.
Both branches return proofs of the identical field equations. -/
@[noinline] def prepared : Plan :=
  match prepared? with
  | some c => c
  | none => plan

theorem prepared_spec {α : Type} (A : Ops α) (P : Params α) (v : Coord → α) (i : Coord) :
    read A (run A P v prepared.instructions) (output prepared.result i) = field A P v i :=
  prepared.spec A P v i

end Circuit

end Arithmetic

end ThreeBody.Space
