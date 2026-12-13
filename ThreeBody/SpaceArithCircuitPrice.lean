module

public import ThreeBody.SpaceArithCircuitCharge

/-! # Quadratic scalar work for a materialized table of any prescribed order -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Arithmetic

namespace Circuit

variable {α β : Type} {A : Ops α} {B : Ops β} {f : α → β}

def chargedAdvance (c : Plan) (A : Ops α) (P : Params α) (a : Row α)
    (n : ℕ) (s : Stage α × Charge) : Stage α × Charge :=
  let t := s.1
  let z := t.state.getD n a
  let pass := chargedSweep A P (output z) n t.history c.instructions
  let next := combineRow A P.delta n (t.state.getD (n-1) a) (c.outputRow A pass.1 n)
  (⟨pass.1,t.state.push next⟩,s.2 + pass.2 + renewal)

lemma chargedAdvance_eq (c : Plan) (A : Ops α) (P : Params α) (a : Row α)
    (n : ℕ) (t : Stage α) :
    chargedAdvance c A P a n (t,operations c n) = (advance c A P a n t,operations c (n+1)) := by
  simp only [chargedAdvance,chargedSweep_eq,operations_step]
  rfl

def priced (c : Plan) (A : Ops α) (P : Params α) (a : Row α) (n : ℕ) : Stage α × Charge :=
  n.fold (fun k _ => chargedAdvance c A P a k) (first a,(0,0))

/-- Closed-form counts for the instrumented program on arbitrary inputs. -/
theorem priced_eq (c : Plan) (A : Ops α) (P : Params α) (a : Row α) (n : ℕ) :
    priced c A P a n = (iterate c A P a n,operations c n) := by
  induction n with
  | zero => simp [priced,iterate,operations,triangle]
  | succ n ih =>
    rw [priced,Nat.fold_succ,← priced,ih,chargedAdvance_eq,iterate_succ]

def totalOps (c : Plan) (n : ℕ) := (operations c n).1 + (operations c n).2

theorem totalOps_eq (c : Plan) (n : ℕ) :
    totalOps c n =
      (count c.instructions).1 * (n*(n+1)) + ((count c.instructions).2+104)*n := by
  unfold totalOps operations
  dsimp only
  rw [← triangle_two n]
  ring

/-- This check is performed on the actual instructions. A different
verified schedule can instead use the general count above. -/
def ordinaryCost (c : Plan) : Bool := decide (count c.instructions = (496,313))

theorem ordinary_ops {c : Plan} (hc : ordinaryCost c = true) (n : ℕ) :
    totalOps c n = 496*(n*(n+1)) + 417*n := by
  rw [totalOps_eq,of_decide_eq_true hc]

theorem ordinary_table {c : Plan} (hc : ordinaryCost c = true) (A : Ops α)
    (P : Params α) (v : Coord → α) (n : ℕ) :
    let q := priced c A P (input v) n
    q.1.state = (tableWith c A P v n).values ∧
    q.2.1 + q.2.2 = 496*(n*(n+1)) + 417*n := by
  rw [priced_eq]
  exact ⟨rfl,ordinary_ops hc n⟩

/-- Twenty table generations with 91 terms each. The price excludes
polynomial readout, rounding, indexing and the cost per scalar operation. -/
theorem twenty_counts {c : Plan} (hc : ordinaryCost c = true) :
    20 * totalOps c 90 = 81995400 := by
  rw [ordinary_ops hc]

end Circuit

end Arithmetic

end ThreeBody.Space
