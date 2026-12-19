module

public import Foam.Code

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


/-- Extraction of one logarithmic residue after a common denominator.
Only linear occurrences of primitives will be needed. -/
def Echo (z f g : ps) := ∃ a : ps, a≠0 ∧ Stack a ∧ Combo z (a*f) (a*g)

namespace Echo
variable {r t : ps}

lemma zero (x : Echo z 0 g) (d : Atom z) (n : z≠0) : g=0 := by
  obtain ⟨a,i,_,u⟩ := x
  rw [mul_zero] at u
  exact (mul_eq_zero.mp (u.zero d n)).resolve_left i

lemma of_combo (k : Combo z f g) : Echo z f g :=
  ⟨1,one_ne_zero,qone.pack,by rwa [one_mul,one_mul]⟩

lemma passive (z : ps) (v : Stack f) : Echo z f 0 := of_combo (Combo.passive z v)
lemma hit {c : ℝ} (x : Pulse z f c) : Echo z f (pc c) := of_combo (Combo.hit x)

lemma scale (x : Echo z f g) (k : Stack r) : Echo z (r*f) (r*g) := by
  obtain ⟨a,n,l,h⟩ := x
  exact ⟨a,n,l,by rw [mul_left_comm a r,mul_left_comm a r]; exact h.scale k⟩

lemma times (x : Echo z f g) (k : Stack r) : Echo z (f*r) (g*r) := by
  rw [mul_comm f r,mul_comm g r];exact x.scale k

lemma unscale (x : Echo z (r*f) (r*g)) (k : Stack r) (v : r≠0) : Echo z f g := by
  obtain ⟨a,n,l,h⟩ := x
  exact ⟨a*r,mul_ne_zero n v,l.mul k,by rwa [mul_assoc,mul_assoc]⟩

lemma clear (v : Stack (r*f)) (k : Stack r) (n : r≠0) : Echo z f 0 :=
  unscale (by rw [mul_zero]; exact passive _ v) k n

lemma add (x : Echo z f g) (y : Echo z r t) : Echo z (f+r) (g+t) := by
  obtain ⟨a,n,l,h⟩ := x
  obtain ⟨b,m,k,j⟩ := y
  refine ⟨a*b,mul_ne_zero n m,l.mul k,?_⟩
  convert (h.scale k).add (j.scale l) using 1 <;> ring

lemma neg (x : Echo z f g) : Echo z (-f) (-g) := by
  simpa only [neg_mul,one_mul] using x.scale qone.neg.pack

lemma sub (x : Echo z f g) (y : Echo z r t) : Echo z (f-r) (g-t) := by
  simpa only [sub_eq_add_neg] using x.add y.neg

lemma unique (x : Echo z f g) (y : Echo z f t) (d : Atom z) (n : z≠0) : g=t := by
  have s := x.sub y
  rw [sub_self] at s
  exact sub_eq_zero.mp (s.zero d n)

lemma sum (s : Finset ι) (k : ∀ i∈s,Echo z (u i) (v i)) :
    Echo z (∑ i∈s,u i) (∑ i∈s,v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact passive _ Stack.nil
  | @insert i s h ih =>
    rw [sum_insert h,sum_insert h]
    exact (k i (mem_insert_self _ _)).add (ih fun j q => k j (mem_insert_of_mem q))

end Echo

#print axioms extract
#print axioms Echo.unique

end Foam
