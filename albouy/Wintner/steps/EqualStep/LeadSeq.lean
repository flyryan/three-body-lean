module

public import EqualStep.Horner
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Data.ZMod.Basic

@[expose] public section
namespace EqualStep.Pack
open Finset

namespace Reject
open Polynomial
noncomputable section
def lead : Seq → ℤ
  | [] => 0
  | [a] => a
  | _::b::v => lead (b::v)

def lift (R : Type) [CommRing R] : Seq → R[X]
  | [] => 0
  | a::v => C (a:R)+X*lift R v

lemma map_lift {R : Type} [CommRing R] (f : ℤ →+* R) (v : Seq) :
    (lift ℤ v).map f=lift R v := by
  induction v with
  | nil => simp [lift]
  | cons a v ih => rw [lift,lift,Polynomial.map_add,Polynomial.map_mul,map_X,map_C,ih];simp

lemma degree {R : Type} [CommRing R] [Nontrivial R] (v : Seq) (h : (lead v:R)≠0) :
    lift R v≠0 ∧ (lift R v).natDegree+1=v.length := by
  induction v with
  | nil => simp [lead] at h
  | cons a v ih =>
    cases v with
    | nil =>
      rw [lead] at h
      simp only [lift,mul_zero,add_zero]
      exact ⟨C_ne_zero.mpr h, by rw [natDegree_C]; rfl⟩
    | cons b v =>
      obtain ⟨e,q⟩:=ih (by rwa [lead] at h)
      have hl : (C (a:R)).natDegree < (X*lift R (b::v)).natDegree := by
        rw [natDegree_C,natDegree_X_mul e];omega
      have hd : (lift R (a::b::v)).natDegree=(lift R (b::v)).natDegree+1 := by
        rw [lift,natDegree_add_eq_right_of_natDegree_lt hl,natDegree_X_mul e]
      constructor
      · intro h
        rw [h,natDegree_zero] at hd
        omega
      · rw [hd,q];rfl

lemma real_eval (t : ℝ) (v : Seq) : Polynomial.eval t (lift ℝ v)=monoEval t v := by
  induction v with
  | nil => simp [lift,monoEval]
  | cons a v ih => rw [lift,eval_add,eval_mul,eval_C,eval_X,ih,monoEval]

end
end Reject

end EqualStep.Pack
