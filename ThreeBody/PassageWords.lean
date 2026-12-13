module

public import ThreeBody.Cancellation

/-! # The crossing blocks of BA8

The delay at each visit can be any natural number. The two returning
words may be different and need not be primitive. The conclusions hold
inside any longer record and across any number of periods.
-/
@[expose] public section
namespace ThreeBody.Crossings
variable {α : Type*}

/-- The word of a closing passage. -/
def joinWord (D : List α) (l : α) (f : ℕ) :=
  D ++ List.replicate (2*f) l ++ D.reverse

/-- The full crossing sequence of one block in BA8. -/
def block (P D : List α) (j k l : α) (d e f : ℕ) :=
  P.reverse ++ List.replicate (2*d) k ++ P ++
    List.replicate (2*e+1) j ++ joinWord D l f

theorem empty_block (D : List α) (l : α) (f : ℕ) : Erases (joinWord D l f) [] := by
  have h := (Erases.even l f).sandwich D D.reverse
  rw [List.append_nil] at h
  exact h.trans (Erases.round_trip D)

/-- Cancel the first returning pair, the odd central run, and the final
excursion. This proof does not enumerate the possible delays. -/
theorem letter (P D : List α) (j k l : α) (d e f : ℕ) :
    Erases (block P D j k l d e f) [j] := by
  have h := (Erases.even k d).sandwich P.reverse P
  rw [List.append_nil] at h
  exact ((h.trans (Erases.return_trip P)).append (Erases.odd j e)).append (empty_block D l f)

theorem middle [DecidableEq α] (i j k x y z : α) (d e f : ℕ) :
    reduce (block [i,j,k,i] [x,y,z,x] j k y d e f) = [j] :=
  normal_unique (letter _ _ _ _ _ _ _ _) True.intro

/-- Crossings in any prescribed list, including a choice of an empty
closing passage. All labels denote the body in the middle. -/
inductive Passage (α : Type*) where
  | step (i j k : α) (D : List α) (l : α) (d e f : ℕ)
  | close (D : List α) (l : α) (f : ℕ)

namespace Passage
def raw : Passage α → List α
  | .step i j k D l d e f => block [i,j,k,i] D j k l d e f
  | .close D l f => joinWord D l f

def code : Passage α → List α
  | .step _ j _ _ _ _ _ _ => [j]
  | .close .. => []

theorem erase (p : Passage α) : Erases p.raw p.code := by
  cases p with
  | step => exact letter _ _ _ _ _ _ _ _
  | close => exact empty_block _ _ _

/-- Blocks may be chosen independently at every occurrence of a symbol. -/
theorem list (w : List (Passage α)) : Erases (w.flatMap raw) (w.flatMap code) := by
  induction w with
  | nil => exact .same _
  | cons a _ ih => exact a.erase.append ih

theorem across [DecidableEq α] (w : List (Passage α)) (before after : List α) :
    reduce (before ++ w.flatMap raw ++ after) = reduce (before ++ w.flatMap code ++ after) :=
  ((list w).sandwich before after).invariant

theorem exact_record [DecidableEq α] (w : List (Passage α)) (h : Reduced (w.flatMap code)) :
    reduce (w.flatMap raw) = w.flatMap code :=
  normal_unique (list w) h

theorem same_hemisphere (w : List (Passage α)) :
    (w.flatMap raw).length % 2 = (w.flatMap code).length % 2 :=
  (list w).parity

end Passage

/-- The period begins at a chosen boundary. Thus any cyclic cut between
complete blocks is allowed. Reduction can cross each of those boundaries. -/
theorem repeat_record [DecidableEq α] (w : List (Passage α)) (periods : ℕ) :
    reduce (List.replicate periods (w.flatMap Passage.raw)).flatten =
    reduce (List.replicate periods (w.flatMap Passage.code)).flatten := by
  apply Erases.invariant
  induction periods with
  | zero => exact .same _
  | succ n ih =>
    rw [List.replicate_succ,List.replicate_succ,List.flatten_cons,List.flatten_cons]
    exact (Passage.list w).append ih

end ThreeBody.Crossings
