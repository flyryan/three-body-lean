module

public import ThreeBody.SpaceNewtonRadixTile
public import ThreeBody.SpaceNewtonBurrauTest

/-! # A composable proposition for closed kernel reductions of the at-rest flight. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Radix
open Ribbon Finset
variable {p n m a b i j l w k : ℕ} {f g : ℕ → ℕ}

/-- The time numerator is on the generator's dyadic grid. Each component of
position and of scaled speed is specified as one integer. Endpoints are
small enough to share between separately checked blocks of the proof. -/
def mark (timeNum R h rq rv : ℕ) (q v : Points) : Box :=
  ⟨(timeNum:ℚ)/268435456,Tile.readAll R 1 q,
   Tile.readAll R ((h:ℚ)/R) v,(rq:ℚ)/R,(rv:ℚ)/R⟩

/-- Permit simultaneous absolute discrepancies in the initial position and speed. -/
def initialSlack : ℚ := 2*1/(2:ℚ)^1200

def release : Box := { Burrau.launch with eq := initialSlack, ev := initialSlack }

def linked (a b : Box) (g : Tile) : Bool :=
  g.check Burrau.model (1/2500) a && Burrau.fits (g.after a) b

/-- Only constructors are a checked step or concatenation at the same box.
In particular a list of unchecked samples cannot be inserted into this proof. -/
inductive Ledger : Box → Box → Prop where
  | step {a b : Box} (g : Tile) (h : linked a b g = true) : Ledger a b
  | join {a b c : Box} : Ledger a b → Ledger b c → Ledger a c

lemma linked_time {a b : Box} {g : Tile} (he : linked a b g = true) :
    a.time + g.span = b.time := by
  obtain ⟨_,hh⟩ := Bool.and_eq_true _ _ |>.mp he
  exact (of_decide_eq_true hh).1

end Radix

end Newton

end ThreeBody.Space
