module

public import ThreeBody.SpaceFlyoutShiftAllow

/-! # A structural sort with the same result as List.mergeSort -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open Tidal Tidal.Shooting Tidal.Shooting.Wave Wave.Sparse Wave.Numerical
namespace Tidal.Shooting.Reduce
variable {α : Type} (le : α → α → Bool)

/-- The proof of equivalence needs no order hypothesis. The explicit
budget removes well-founded recursion from the reduction path. -/
def join : ℕ → List α → List α → List α
  | 0, x, y => x ++ y
  | _+1, [], y => y
  | _+1, x, [] => x
  | n+1, a::x, b::y =>
    if le a b then a::join n x (b::y) else b::join n (a::x) y

lemma join_eq (n : ℕ) (x y : List α) (h : x.length + y.length ≤ n) :
    join le n x y = List.merge x y le := by
  induction n generalizing x y with
  | zero =>
    simp only [Nat.le_zero, Nat.add_eq_zero_iff,List.length_eq_zero_iff] at h
    rw [h.1,h.2,join,List.nil_merge];rfl
  | succ n ih =>
    cases x with
    | nil => rw [join,List.nil_merge]
    | cons a x =>
      cases y with
      | nil => simp [join]
      | cons b y =>
        simp only [join,List.cons_merge_cons]
        split <;> congr 1 <;> apply ih <;> simp only [List.length_cons] at * <;> omega

def organize : ℕ → List α → List α
  | 0, x => x
  | _+1, [] => []
  | _+1, [a] => [a]
  | n+1, a::b::xs =>
    let x := a::b::xs
    let m := (x.length+1)/2
    join le x.length (organize n (x.take m)) (organize n (x.drop m))

lemma organize_eq (n : ℕ) (x : List α) (h : x.length ≤ n) :
    organize le n x = x.mergeSort le := by
  induction n generalizing x with
  | zero =>
    rw [Nat.le_zero,List.length_eq_zero_iff] at h
    simp [h,organize]
  | succ n ih =>
    cases x with
    | nil => simp [organize]
    | cons a x =>
      cases x with
      | nil => simp [organize]
      | cons b xs =>
        rw [organize]
        simp only [List.length_cons] at h
        rw [ih _ (by simp only [List.length_take,List.length_cons];omega),
          ih _ (by simp only [List.length_drop,List.length_cons];omega),join_eq]
        · rw [← List.mergeSort_append,List.take_append_drop]
          all_goals simp only [List.length_take,List.length_drop]; omega
        simp only [List.length_mergeSort,List.length_take,List.length_drop]
        omega

def sort (x : List α) := organize le x.length x

lemma sort_eq (x : List α) : sort le x = x.mergeSort le :=
  organize_eq le x.length x le_rfl

end Tidal.Shooting.Reduce

end ThreeBody.Space
