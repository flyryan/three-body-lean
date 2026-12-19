module

public import Foam.Filter

@[expose] public section
noncomputable section
namespace Foam
open Set Filter Topology Polynomial

local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
variable {a b f g w : ps}

inductive Stack : ps → Prop
| nil : Stack 0
| cons {f g : ps} (u : Atom f) (v : Stack g) : Stack (f+g)

lemma Atom.pack (u : Atom f) : Stack f := by
  simpa only [add_zero] using Stack.cons u .nil

lemma QuotientGerm.pack (u : QuotientGerm f) : Stack f := u.atom.pack

namespace Stack

lemma add (u : Stack f) (v : Stack g) : Stack (f+g) := by
  induction u with
  | nil => rwa [zero_add]
  | cons h _ ih => rw [add_assoc]; exact cons h ih

lemma times (u : Stack f) (v : Atom g) : Stack (g*f) := by
  induction u with
  | nil => rw [mul_zero]; exact nil
  | cons h _ ih => rw [mul_add]; exact cons (v.mul h) ih

lemma mul (u : Stack f) (v : Stack g) : Stack (f*g) := by
  induction u with
  | nil => rw [zero_mul]; exact nil
  | cons h _ ih => rw [add_mul]; exact (v.times h).add ih

lemma pow (u : Stack f) (n : ℕ) : Stack (f^n) := by
  induction n with
  | zero => rw [pow_zero]; exact qone.pack
  | succ n ih => rw [pow_succ];exact ih.mul u

lemma neg (u : Stack f) : Stack (-f) := by
  simpa only [neg_mul,one_mul] using qone.neg.pack.mul u

lemma sub (u : Stack f) (v : Stack g) : Stack (f-g) := by
  rw [sub_eq_add_neg];exact u.add v.neg

lemma derive (u : Stack f) : Stack (tick f) := by
  induction u with
  | nil => rw [tick,map_zero,mul_zero];exact nil
  | cons h _ ih =>
    rw [show ∀ f g, tick (f+g)=tick f+tick g by intros;unfold tick;rw [map_add,mul_add]]
    exact cons h.derive ih

lemma sum {ι : Type*} (s : Finset ι) {p : ι → ps}
    (u : ∀ i∈s, Stack (p i)) : Stack (∑ i∈s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact nil
  | @insert i s k ih =>
    rw [Finset.sum_insert k]
    exact (u i (Finset.mem_insert_self _ _)).add (ih (fun j y => u j (Finset.mem_insert_of_mem y)))

end Stack

variable {z : ps} {n j : ℕ}

lemma Shade.add (u : Shade z n f) (v : Shade z j g) : Shade z (n+j) (f+g) := by
  induction u with
  | nil => rwa [zero_add,zero_add]
  | cons h k _ ih =>
    rw [Nat.succ_add,add_assoc]
    exact cons h k ih

lemma Shade.pack (u : Shade z n f) : Stack f := by
  induction u with
  | nil => exact .nil
  | cons h _ _ ih => exact .cons h ih

end Foam
