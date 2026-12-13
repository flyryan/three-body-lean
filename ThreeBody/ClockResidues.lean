module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.NormNum

/-! # The 35 forbidden residues in the 36-observation experiment

The six rows of the Boolean formula are written out independently of the
forbidden residues. The proof uses coprime products to relate the two.
-/
@[expose] public section
namespace ThreeBody.Probes

abbrev digits := ℕ × ℕ × ℕ × ℕ × ℕ

def read (k : ℕ) : digits := (k%3,k%5,k%7,k%11,k%13)

def satisfies (z : digits) : Prop :=
  let (a,b,c,d,e) := z
  a < 2 ∧ b < 2 ∧ c < 2 ∧ d < 2 ∧ e < 2 ∧
    (a = 1 ∨ b = 0 ∨ c = 1) ∧ (a = 0 ∨ d = 1) ∧ (b = 1 ∨ e = 1) ∧
    (c = 0 ∨ d = 1 ∨ e = 0) ∧ (d = 0 ∨ a = 1 ∨ e = 1) ∧ (a = 0 ∨ b = 0 ∨ c = 0)

def primes : Finset ℕ := {3,5,7,11,13}

def badDigits : Finset (ℕ × ℕ) :=
  primes.biUnion fun p => (Finset.Ico 2 p).image fun r => (p,r)

def badRows : Finset (ℕ × ℕ) :=
  {(33,22),(65,0),(105,1),(105,21),(429,78),(1001,638)}

def forbidden := badDigits ∪ badRows

def avoids (s : Finset (ℕ × ℕ)) (k : ℕ) : Prop := ∀ z ∈ s, k % z.1 ≠ z.2

theorem schedule : forbidden.card = 35 ∧
    ∀ z ∈ forbidden, 3 ≤ z.1 ∧ z.2 < z.1 ∧ z.1 ∣ 15015 := by decide

theorem bits (k : ℕ) : avoids badDigits k ↔ ∀ p ∈ primes, k%p < 2 := by
  constructor
  · intro h p hp
    have hp' : 0 < p := (show ∀ p ∈ primes, 0 < p by decide) p hp
    by_contra! hn
    exact h (p,k%p) (Finset.mem_biUnion.mpr
      ⟨p,hp,Finset.mem_image.mpr ⟨_,Finset.mem_Ico.mpr ⟨hn,Nat.mod_lt _ hp'⟩,rfl⟩⟩) rfl
  intro h z hz
  obtain ⟨p,hp,hr⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨r,hpr,rfl⟩ := Finset.mem_image.mp hr
  exact ((h _ hp).trans_le (Finset.mem_Ico.mp hpr).1).ne

lemma split {p q : ℕ} (a b : ℕ) (co : Nat.Coprime p q) :
    a % (p*q) = b % (p*q) ↔ a%p = b%p ∧ a%q = b%q :=
  (Nat.modEq_and_modEq_iff_modEq_mul co).symm

lemma row (k : ℕ) :
    avoids badRows k ↔
      ¬(k%3 = 1 ∧ k%11 = 0) ∧ ¬(k%5 = 0 ∧ k%13 = 0) ∧
      ¬(k%3 = 1 ∧ k%5 = 1 ∧ k%7 = 1) ∧ ¬(k%3 = 0 ∧ k%5 = 1 ∧ k%7 = 0) ∧
      ¬(k%3 = 0 ∧ k%11 = 1 ∧ k%13 = 0) ∧ ¬(k%7 = 1 ∧ k%11 = 0 ∧ k%13 = 1) := by
  simp only [avoids,badRows,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq,ne_eq]
  rw [show k%33 = 22 ↔ _ from split k 22 (by decide : Nat.Coprime 3 11),
    show k%65 = 0 ↔ _ from split k 0 (by decide : Nat.Coprime 5 13),
    show k%105 = 1 ↔ _ from split k 1 (by decide : Nat.Coprime 3 (5*7)),
    show k%105 = 21 ↔ _ from split k 21 (by decide : Nat.Coprime 3 (5*7)),
    show k%429 = 78 ↔ _ from split k 78 (by decide : Nat.Coprime 3 (11*13)),
    show k%1001 = 638 ↔ _ from split k 638 (by decide : Nat.Coprime 7 (11*13)),
    split k 1 (by decide : Nat.Coprime 5 7),split k 21 (by decide : Nat.Coprime 5 7),
    split k 78 (by decide : Nat.Coprime 11 13),split k 638 (by decide : Nat.Coprime 11 13)]

theorem decode (k : ℕ) : avoids forbidden k ↔ satisfies (read k) := by
  have hu : avoids forbidden k ↔ avoids badDigits k ∧ avoids badRows k := by
    simp only [avoids,forbidden,Finset.forall_mem_union]
  rw [hu,bits,row]
  simp only [primes,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq,read,satisfies]
  generalize k%3 = a, k%5 = b, k%7 = c, k%11 = d, k%13 = e
  omega

theorem read_eq (a b : ℕ) : read a = read b ↔ a % 15015 = b % 15015 := by
  rw [show a%15015 = b%15015 ↔ _ from split a b (by decide : Nat.Coprime 3 (5*(7*(11*13)))),
    split a b (by decide : Nat.Coprime 5 (7*(11*13))),
    split a b (by decide : Nat.Coprime 7 (11*13)),
    split a b (by decide : Nat.Coprime 11 13)]
  simp only [read,Prod.mk.injEq]

end ThreeBody.Probes
