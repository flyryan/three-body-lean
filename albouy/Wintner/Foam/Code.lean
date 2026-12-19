module

public import Foam.Linear
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
noncomputable section
namespace Foam
open Set Filter Topology Polynomial

local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
variable {a b f g w : ps}

open Finset
variable {z : ps} {ι : Type*} {s : Finset ι} {u v : ι → ps} {p : ι → ℝ}


/-- A linear combination of primitives, plus an algebraic offset. -/
def Combo (z f g : ps) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (a b : J → ps) (c : J → ℝ),
    (∀ j, Stack (a j)) ∧ (∀ j, Pulse z (b j) (c j)) ∧
    Stack (f-∑ j, a j*b j) ∧ g=∑ j,a j*pc (c j)

namespace Combo
variable {r t : ps}

lemma zero (x : Combo z 0 g) (d : Atom z) (n : z≠0) : g=0 := by
  obtain ⟨_,_,_,_,_,j,y,w,rfl⟩ := x
  apply extract d n (fun i _ => j i) (fun i _ => y i)
  simpa only [zero_sub,neg_neg] using w.neg

lemma passive (z : ps) (x : Stack f) : Combo z f 0 := by
  refine ⟨Empty,inferInstance,Empty.elim,Empty.elim,Empty.elim,(fun j => nomatch j),(fun j => nomatch j),?_,?_⟩
  · simpa using x
  · simp

lemma hit {c : ℝ} (x : Pulse z f c) : Combo z f (pc c) := by
  refine ⟨Unit,inferInstance,fun _=>1,fun _=>f,fun _=>c,fun _=>qone.pack,fun _=>x,?_,?_⟩
  · simpa using Stack.nil
  · simp

lemma scale (x : Combo z f g) (k : Stack r) : Combo z (r*f) (r*g) := by
  obtain ⟨J,_,a,b,c,w,l,h,i⟩ := x
  refine ⟨J,inferInstance,fun j=>r*a j,b,c,fun j=>k.mul (w j),l,?_,?_⟩
  · simpa only [mul_sub,mul_sum,mul_assoc] using k.mul h
  · simp only [i,mul_sum,mul_assoc]

lemma add (x : Combo z f g) (y : Combo z r t) : Combo z (f+r) (g+t) := by
  obtain ⟨J,_,a,b,c,w,l,h,i⟩ := x
  obtain ⟨K,_,u,v,p,d,e,h',i'⟩ := y
  refine ⟨J ⊕ K,inferInstance,Sum.elim a u,Sum.elim b v,Sum.elim c p,
    fun j => by cases j with | inl j=> exact w j | inr j=> exact d j,
    fun j => by cases j with | inl j=> exact l j | inr j=> exact e j,?_,?_⟩
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
    convert h.add h' using 1
    ring
  · simp only [i,i',Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

end Combo

end Foam
