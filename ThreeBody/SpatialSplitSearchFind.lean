module

public import ThreeBody.SpatialSplitSearchSides

/-! # The executable count, first index and complete query trace -/
@[expose] public section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace SplitSearch
open Rarity.Arc Rarity.MassBand Rarity.MassProbe
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}
variable {a d f w h z l o p : ℝ}
variable {m D X R : ℝ}
variable {L H P U A B J : ℕ}

structure Result where
  first : ℕ
  count : ℕ
  trace : List ℕ
  deriving Repr

def leftRun (F : ℕ → Bool) (n : ℕ) :=
  scan (leftTest F n) n.log2 0 (pivot n-1)
def rightRun (F : ℕ → Bool) (n : ℕ) :=
  scan (rightTest F n) n.log2 0 (n/2-pivot n)

def combine (p : ℕ) (center : Bool) (a b : Run) : Result :=
  let first := if center || decide (0<a.stop) then p-a.stop else p+1
  let count := a.stop + (if center then 1 else 0) + b.stop
  let trace := p :: (a.trace.map (fun i => p-1-i) ++ b.trace.map (fun i => p+1+i))
  ⟨first,count,trace⟩

def search (F : ℕ → Bool) (n : ℕ) :=
  combine (pivot n) (F (pivot n)) (leftRun F n) (rightRun F n)

/-- For rational heavy mass a in common mass units and n total lighter units.
If count is positive, first is the least light mass needing order eighteen. -/
def solve (a : ℚ) (n : ℕ) := search (query a n) n

structure Pair (F : ℕ → Bool) (n : ℕ) (a b : Run) : Prop where
  enough : 2≤n
  left : Spec (leftTest F n) 0 (pivot n-1) n.log2 a
  right : Spec (rightTest F n) 0 (n/2-pivot n) n.log2 b

variable {F : ℕ → Bool} {a b : Run}

lemma runs (g : Profile F n X) (h : Optimal D X) (hn : 2≤n) (hd : n≤10^60) :
    Pair F n (leftRun F n) (rightRun F n) := by
  have hp := (pivot_range hn).2
  have hl := half_bound n
  exact ⟨hn,scan_ok (g.left h hn) (Nat.zero_le _) (by omega),
    scan_ok (g.right h hn hd) (Nat.zero_le _) (by omega)⟩

lemma Pair.western (g : Pair F n a b) (hp : 0<j) (hj : j<pivot n) :
    F j=true ↔ pivot n-a.stop≤ j := by
  have h := g.left.answer (pivot n-1-j) (Nat.zero_le _) (by omega)
  rw [leftTest,show pivot n-1-(pivot n-1-j)=j by omega] at h
  rw [h]
  omega

lemma Pair.eastern (g : Pair F n a b) (hp : pivot n < j) (hj : j≤n/2) :
    F j=true ↔ j≤pivot n+b.stop := by
  have h := g.right.answer (j-(pivot n+1)) (Nat.zero_le _) (by omega)
  rw [rightTest,show pivot n+1+(j-(pivot n+1))=j by omega] at h
  rw [h]
  omega

end SplitSearch
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
