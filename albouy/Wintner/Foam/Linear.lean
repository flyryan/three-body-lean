module

public import Foam.Combine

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


lemma constant_case (d : Atom z) (n : z≠0) (t : ∀ i∈s, Stack (u i))
    (k : ∀ i∈s, Pulse z (v i) (p i)) (e : Stack (∑ i∈s, u i*v i))
    (r : ∀ j∈s, bracket (u j) (∑ i∈s,u i*pc (p i))=0) :
    ∑ i∈s,u i*pc (p i)=0 := by
  let A := ∑ i∈s,u i*pc (p i)
  by_contra f
  have m : Stack A := Stack.sum s (fun i w => (t i w).mul (qC _).pack)
  have x (i : ι) : ∃ c : ℝ, i∈s → u i=pc c*A := by
    by_cases b : i∈s
    · obtain ⟨c,h⟩ := bracket_ratio f (r i b)
      exact ⟨c,fun _ => h⟩
    exact ⟨0,fun h => (b h).elim⟩
  choose c l using x
  have w := Pulse.sum z s fun i y => (k i y).scale (c i)
  have j : Stack (A*(∑ i∈s,pc (c i)*v i)) := by
    convert e using 1
    rw [mul_sum]
    exact sum_congr rfl fun i y => by rw [l i y];ring
  have q := w.cancel d n m f j
  apply f
  have y : A=pc (∑ i∈s,c i*p i)*A := by
    change ∑ i∈s,u i*pc (p i)=_
    rw [map_sum,sum_mul]
    exact sum_congr rfl fun i y => by rw [l i y,map_mul];ring
  exact y.trans (by rw [q,map_zero,zero_mul])

/-- If a combination of primitives lands in the coefficient ring,
the corresponding extracted constants cancel with the same multipliers. -/
theorem extract (d : Atom z) (n : z≠0) (t : ∀ i∈s, Stack (u i))
    (k : ∀ i∈s, Pulse z (v i) (p i)) (e : Stack (∑ i∈s, u i*v i)) :
    ∑ i∈s,u i*pc (p i)=0 := by
  classical
  induction s using Finset.strongInductionOn generalizing u with
  | _ s ih =>
    apply constant_case d n t k e
    intro j m
    have y := eliminate d n (t j m) t k e
    rw [bracket_sum]
    simp_rw [bracket_right]
    rw [←add_sum_erase _ _ m,bracket_self,zero_mul,zero_add]
    apply ih (s.erase j) (erase_ssubset m)
      (fun i w => bracket_stack (t j m) (t i (mem_erase.mp w).2))
      (fun i w => k i (mem_erase.mp w).2)
    rw [←add_sum_erase _ _ m,bracket_self,zero_mul,zero_add] at y
    exact y

end Foam
