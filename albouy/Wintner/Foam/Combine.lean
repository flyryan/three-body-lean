module

public import Foam.Pulse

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

/-- A Wronskian with one extra power of the variable, removing
a primitive while keeping its derivative in the coefficient ring. -/
def bracket (a f : ps) := px*(a*tick f-f*tick a)

lemma bracket_self (a : ps) : bracket a a=0 := by rw [bracket,sub_self,mul_zero]

lemma bracket_stack (h : Stack a) (k : Stack b) : Stack (bracket a b) :=
  qX.pack.mul ((h.mul k.derive).sub (k.mul h.derive))

lemma bracket_sum (a : ps) (s : Finset ι) (u : ι → ps) :
    bracket a (∑ i∈s,u i)=∑ i∈s,bracket a (u i) := by
  simp only [bracket,tick,map_sum,mul_sum,sum_mul,←sum_sub_distrib]

lemma bracket_right (a b : ps) (r : ℝ) :
    bracket a (b*pc r)=bracket a b*pc r := by
  unfold bracket
  rw [tick_mul,show tick (pc r)=0 by rw [tick,PowerSeries.derivative_C,mul_zero]];ring

lemma bracket_ratio (h : a≠0) (k : bracket b a=0) : ∃ c : ℝ, b=pc c*a := by
  apply proportional h
  rw [bracket] at k
  have z := (mul_eq_zero.mp k).resolve_left PowerSeries.X_ne_zero
  linear_combination -z

lemma eliminate (d : Atom z) (n : z≠0) (h : Stack a)
    (t : ∀ i∈s, Stack (u i)) (k : ∀ i∈s, Pulse z (v i) (p i))
    (e : Stack (∑ i∈s, u i*v i)) :
    Stack (∑ i∈s, bracket a (u i)*v i) := by
  have b := bracket_stack h e
  rw [bracket_sum] at b
  have c := Stack.sum s fun i b=> (h.mul (t i b)).mul ((k i b).measured d n)
  convert b.sub c using 1
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [bracket,tick_mul]
  ring

lemma Pulse.sum (z : ps) (s : Finset ι) (k : ∀ i∈s, Pulse z (v i) (p i)) :
    Pulse z (∑ i∈s, v i) (∑ i∈s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact Pulse.zero _
  | @insert i s h ih =>
    rw [sum_insert h,sum_insert h]
    exact (k i (mem_insert_self _ _)).add (ih fun j q => k j (mem_insert_of_mem q))

end Foam
