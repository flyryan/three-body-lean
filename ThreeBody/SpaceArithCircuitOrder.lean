module

public import ThreeBody.SpaceArithCircuitCompile

/-! # Verifying references using only the stored instruction listing -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Arithmetic

namespace Circuit

deriving instance DecidableEq, Hashable for Instruction

def earlier (k : ℕ) : Instruction → Prop
  | .atom _ => True
  | .bin _ i j => i < k ∧ j < k

instance (k : ℕ) (a : Instruction) : Decidable (earlier k a) := by
  cases a <;> unfold earlier <;> infer_instance

def nameOf (t : Tape) : Instruction → Formula
  | .atom a => .atom a
  | .bin op i j => .bin op (address t i) (address t j)

lemma nameOf_push {t : Tape} {i : ℕ} {a : Instruction}
    (hi : i ≤ t.size) (ha : earlier i a) (b : Instruction) :
    nameOf (t.push b) a = nameOf t a := by
  cases a with
  | atom => rfl
  | bin op j k =>
    rw [earlier] at ha
    rw [nameOf,address_push,address_push,ite_eq_right (ha.1.trans_le hi).ne,
      ite_eq_right (ha.2.trans_le hi).ne,nameOf]

lemma address_here (t : Tape) (a : Instruction) :
    address (t.push a) t.size = nameOf t a := by
  rw [address_push,ite_eq_left rfl]
  cases a with
  | atom a => exact symbolic_atom a
  | bin op i j => exact symbolic_bin op (address t i) (address t j)

/-- The program need not be trusted. Any earlier references selected by
the checker have their intended values on the final tape. -/
theorem address_of_read {t : Tape} {i : ℕ} {a : Instruction}
    (hi : t[i]? = some a) (ha : earlier i a) : address t i = nameOf t a := by
  induction t using tape_induct with
  | base => simp at hi
  | step t b ih =>
    rw [Array.getElem?_push] at hi
    split at hi
    · rename_i he
      subst i
      have hab := Option.some.inj hi
      subst b
      rw [address_here,nameOf_push le_rfl ha]
    · rename_i hne
      have hl : i < t.size := by
        by_contra hn
        simp [hn] at hi
      rw [address_push,ite_eq_right hne,ih hi,nameOf_push hl.le ha]

abbrev Index := Std.HashMap Instruction ℕ

/-- The index is only a suggestion. The equality and index order are
rechecked directly on the program. -/
def lookup (t : Tape) (d : Index) (a : Instruction) : Option ℕ :=
  match d[a]? with
  | none => none
  | some i => if t[i]? = some a ∧ earlier i a then some i else none

theorem lookup_spec {t : Tape} {d : Index} {a : Instruction} {i : ℕ}
    (h : lookup t d a = some i) : address t i = nameOf t a := by
  unfold lookup at h
  split at h
  · contradiction
  split at h
  · rename_i hit
    have he := Option.some.inj h
    subst i
    exact address_of_read hit.1 hit.2
  contradiction

end Circuit

end Arithmetic

end ThreeBody.Space
