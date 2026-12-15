module

public import ThreeBody.SpatialNamesInterval

/-! # A valid precision oracle with dyadic value for each program -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Names
open Enclosures
open Nat.Partrec (Code)
open Nat.Partrec.Code
variable {c : Code} {n k : ℕ}

open Classical

/-- The real value is a specification. Its integer approximations never
have to decide which branch is taken. -/
def value (c : Code) := if h : Seen c then gap (Nat.find h+1) else 0

lemma dyadic (c : Code) : value c = 0 ∨ ∃ k, value c = gap (k+1) := by
  unfold value
  split
  next h => exact .inr ⟨Nat.find h,rfl⟩
  next => exact .inl rfl

lemma bound (c : Code) : |value c| ≤ 1/2 := by
  rcases dyadic c with h|⟨k,h⟩
  · rw [h,abs_zero]; norm_num
  rw [h,abs_of_pos (gap_pos _)]
  exact narrow k

lemma positive : value c ≠ 0 ↔ (eval c 0).Dom := by
  rw [←seen_iff]
  unfold value
  split
  next h => exact iff_of_true (gap_pos _).ne' h
  next h => exact iff_of_false (by simp) h

lemma zero_iff : value c = 0 ↔ ¬ (eval c 0).Dom := by rw [←positive,not_not]

theorem represents (c : Code) : Rep (stream c) (value c) := by
  constructor
  · intro n
    change |value c - Enclosures.read n (mid c n)| ≤ Enclosures.read n 1
    rw [read_one]
    by_cases h : Seen c
    · rw [value,dite_eq_left h]
      have he : ∀ j < Nat.find h, ¬ Stops c j := fun _ hj => Nat.find_min h hj
      rcases lt_or_ge (Nat.find h) n with hn|hn
      · rw [after (Nat.find_spec h) he hn,sub_self,abs_zero]
        exact (gap_pos _).le
      rw [before (fun j hj => he j (hj.trans_le hn))]
      simpa only [Nat.cast_zero,Enclosures.read,Int.cast_zero,zero_mul,sub_zero,abs_of_pos (gap_pos _)]
        using prior (Nat.le.step hn)
    have hh : ∀ j < n, ¬ Stops c j := fun j _ hj => h ⟨j,hj⟩
    rw [value,dite_eq_right h,before hh]
    simpa only [Nat.cast_zero,Enclosures.read,Int.cast_zero,zero_mul,sub_zero,abs_zero]
      using (gap_pos n).le
  · simpa only [stream,read_one] using gap_zero

end Names

end ThreeBody.Space
