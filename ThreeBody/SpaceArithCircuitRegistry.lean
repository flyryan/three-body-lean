module

public import ThreeBody.SpaceArithCircuitRun

/-! # A cache whose entries name the exact subexpressions already computed -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Arithmetic

namespace Circuit

/-- Every occupied cache entry refers to an existing instruction with
the claimed symbolic value. Hash collisions cannot substitute values. -/
structure Registry where
  tape : Tape
  memo : Std.HashMap Formula ℕ
  sound : ∀ x k, memo[x]? = some k → k < tape.size ∧ address tape k = x

def Registry.empty : Registry where
  tape := #[]
  memo := ∅
  sound x k h := by simp at h

def Has (s : Registry) (x : Formula) : Prop := ∃ k, s.memo[x]? = some k

def Extends (s t : Registry) : Prop := ∀ x, Has s x → Has t x

def Registry.index (s : Registry) (x : Formula) := s.memo[x]?.getD 0

variable {s t w : Registry} {x y : Formula}

lemma Extends.refl (s : Registry) : Extends s s := fun _ h => h

lemma Extends.trans (h₁ : Extends s t) (h₂ : Extends t w) : Extends s w :=
  fun x hx => h₂ x (h₁ x hx)

lemma Has.at_index (h : Has s x) : s.index x < s.tape.size ∧ address s.tape (s.index x) = x := by
  obtain ⟨k,hk⟩ := h
  simpa only [Registry.index,hk,Option.getD_some] using s.sound x k hk

def record (s : Registry) (x : Formula) (a : Instruction)
    (h : a.value symbolic symbols variableAt (resolve s.tape) = x) : Registry where
  tape := s.tape.push a
  memo := s.memo.insert x s.tape.size
  sound y k hy := by
    rw [Std.HashMap.getElem?_insert] at hy
    rw [Array.size_push,address_push]
    split at hy
    · rename_i hxy
      have he := beq_iff_eq.mp hxy
      subst y
      have hk := Option.some.inj hy
      subst k
      simp only [Nat.lt_succ_self,ite_true,true_and]
      exact h
    · obtain ⟨hlt,he⟩ := s.sound y k hy
      rw [ite_eq_right hlt.ne]
      exact ⟨Nat.lt_succ_of_lt hlt,he⟩

lemma record_has (s : Registry) (x : Formula) (a : Instruction)
    (h : a.value symbolic symbols variableAt (resolve s.tape) = x) :
    Has (record s x a h) x := by
  refine ⟨s.tape.size,?_⟩
  simp [record]

lemma record_extends (s : Registry) (x : Formula) (a : Instruction)
    (h : a.value symbolic symbols variableAt (resolve s.tape) = x) :
    Extends s (record s x a h) := by
  rintro y ⟨k,hk⟩
  by_cases he : x = y
  · subst y
    exact record_has s x a h
  refine ⟨k,?_⟩
  simp [record,Std.HashMap.getElem?_insert,he,hk]

end Circuit

end Arithmetic

end ThreeBody.Space
