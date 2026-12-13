module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Linarith

/-! # Adjacent pairs of equal crossings

Erasure remembers the direction of each rewriting step. A cancellation
argument below therefore cannot insert additional crossings. The
normal form is the unique reduced result, even when consecutive runs
meet across block boundaries.
-/
@[expose] public section
namespace ThreeBody.Crossings
variable {α : Type*}

/-- Delete neighboring equal letters, anywhere in a finite word. -/
inductive Erases : List α → List α → Prop
  | same (w) : Erases w w
  | pair (a : α) (w) : Erases (a :: a :: w) w
  | keep (a : α) {v w} : Erases v w → Erases (a :: v) (a :: w)
  | trans {u v w} : Erases u v → Erases v w → Erases u w

namespace Erases
variable {u v w z : List α}

theorem right (h : Erases u v) (w : List α) : Erases (u ++ w) (v ++ w) := by
  induction h with
  | same => exact same _
  | pair => exact pair _ _
  | keep a _ ih => exact keep a ih
  | trans _ _ a b => exact a.trans b

theorem left (u : List α) (h : Erases v w) : Erases (u ++ v) (u ++ w) := by
  induction u with
  | nil => exact h
  | cons a _ ih => exact keep a ih

theorem append (h : Erases u v) (g : Erases w z) : Erases (u ++ w) (v ++ z) :=
  (h.right w).trans (g.left v)

theorem sandwich (h : Erases u v) (p q : List α) :
    Erases (p ++ u ++ q) (p ++ v ++ q) :=
  (h.left p).right q

theorem even (a : α) (n : ℕ) : Erases (List.replicate (2*n) a) [] := by
  induction n with
  | zero => exact same _
  | succ n ih =>
    rw [Nat.mul_succ, List.replicate_succ, List.replicate_succ]
    exact (pair _ _).trans ih

theorem odd (a : α) (n : ℕ) : Erases (List.replicate (2*n+1) a) [a] := by
  rw [List.replicate_succ]
  exact keep a (even a n)

theorem round_trip (u : List α) : Erases (u ++ u.reverse) [] := by
  induction u with
  | nil => exact same _
  | cons a l ih =>
    rw [List.reverse_cons,List.cons_append, ← List.append_assoc]
    exact (keep a (ih.right [a])).trans (pair a [])

theorem return_trip (u : List α) : Erases (u.reverse ++ u) [] := by
  simpa only [List.reverse_reverse] using round_trip u.reverse

theorem length (h : Erases u v) : ∃ n : ℕ, u.length = v.length + 2*n := by
  induction h with
  | same => exact ⟨0,by simp⟩
  | pair => exact ⟨1,by simp [Nat.add_assoc]⟩
  | keep _ _ ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n,by simp only [List.length_cons]; omega⟩
  | trans _ _ a b =>
    obtain ⟨i,hi⟩ := a
    obtain ⟨j,hj⟩ := b
    exact ⟨i+j,by omega⟩

theorem parity (h : Erases u v) : u.length % 2 = v.length % 2 := by
  obtain ⟨n,hn⟩ := h.length
  omega

end Erases

/-- A linear word with no two consecutive identical letters. -/
def Reduced : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: w => a ≠ b ∧ Reduced (b :: w)

theorem Reduced.tail {a : α} {w : List α} (h : Reduced (a :: w)) : Reduced w := by
  cases w with
  | nil => exact True.intro
  | cons b w => exact h.2

variable [DecidableEq α]

def push (a : α) : List α → List α
  | [] => [a]
  | b :: v => if a = b then v else a :: b :: v

def reduce : List α → List α
  | [] => []
  | a :: v => push a (reduce v)

theorem reduced_push (a : α) {v : List α} (h : Reduced v) : Reduced (push a v) := by
  cases v with
  | nil => exact True.intro
  | cons b w =>
    rw [push]
    split
    · exact h.tail
    exact ⟨by assumption,h⟩

theorem normal (v : List α) : Reduced (reduce v) := by
  induction v with
  | nil => exact True.intro
  | cons a _ ih => exact reduced_push a ih

theorem push_twice (a : α) {v : List α} (h : Reduced v) : push a (push a v) = v := by
  cases v with
  | nil => simp [push]
  | cons b w =>
    by_cases e : a = b
    · subst b
      cases w with
      | nil => simp [push]
      | cons c w => simp [push,show a ≠ c from h.1]
    simp [push,e]

theorem Erases.invariant {v w : List α} (h : Erases v w) : reduce v = reduce w := by
  induction h with
  | same => rfl
  | pair a w => exact push_twice a (normal w)
  | keep a _ ih => exact congrArg (push a) ih
  | trans _ _ a b => exact a.trans b

theorem normal_reached (v : List α) : Erases v (reduce v) := by
  induction v with
  | nil => exact .same _
  | cons a v ih =>
    apply (Erases.keep a ih).trans
    rw [reduce]
    cases reduce v with
    | nil => exact .same _
    | cons b w =>
      rw [push]
      split
      · rename_i e
        subst b
        exact .pair _ _
      exact .same _

theorem Reduced.fixed {w : List α} (h : Reduced w) : reduce w = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [reduce,ih h.tail]
    cases w with
    | nil => rfl
    | cons b w => simp [push,show a ≠ b from h.1]

theorem normal_unique {v w : List α} (h : Erases v w) (hw : Reduced w) :
    reduce v = w := h.invariant.trans hw.fixed

end ThreeBody.Crossings
