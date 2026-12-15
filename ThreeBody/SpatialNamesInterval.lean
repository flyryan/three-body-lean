module

public import ThreeBody.SpatialNamesCode

/-! # Before and after the first successful bounded evaluation -/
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

lemma start (c : Code) : mid c 0 = 0 := rfl

lemma next (c : Code) (n : ℕ) : mid c (n+1) = update c (n,mid c n) := rfl

lemma before (hn : ∀ j < n, ¬ Stops c j) : mid c n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hb := hn k (Nat.lt_succ_self k)
    have hh := ih (fun j hj => hn j (Nat.lt_succ_of_lt hj))
    unfold Stops at hb
    simp [next,update,hh,Bool.eq_false_iff.mpr hb]

lemma first (hk : Stops c k) (he : ∀ j < k, ¬ Stops c j) : mid c (k+1) = 1 := by
  unfold Stops at hk
  simp [next,update,before he,hk]

lemma after (hk : Stops c k) (he : ∀ j < k, ¬ Stops c j) (hn : k < n) :
    Enclosures.read n (mid c n) = gap (k+1) := by
  induction n, hn using Nat.le_induction with
  | base => rw [first hk he]; exact read_one _
  | succ m _ ih =>
    have hz : mid c m ≠ 0 := by
      intro hh
      have ha := gap_pos (k+1)
      rw [←ih,hh] at ha
      simp [Enclosures.read] at ha
    rw [next]
    simp only [update,ite_eq_right hz]
    simp only [Enclosures.read,gap,Int.cast_natCast,Nat.cast_mul,Nat.cast_ofNat,pow_succ] at ih ⊢
    rw [←ih]
    push_cast
    ring

lemma prior (h : n ≤ k+1) : gap (k+1) ≤ gap n :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

lemma narrow (k : ℕ) : gap (k+1) ≤ 1/2 := by
  have hh := prior (k:=k) (by omega : 1 ≤ k+1)
  simpa only [gap,pow_one] using hh

end Names

end ThreeBody.Space
