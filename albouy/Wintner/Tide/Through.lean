module

public import Tide.Gain

@[expose] public section
noncomputable section
namespace Tide
open Set Filter Topology Polynomial
open Foam Horizon Reef
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
local notation "bk" => PowerSeries (PowerSeries ℝ)
local notation "bc" => (PowerSeries.C (R:=ps))
local notation "bx" => (PowerSeries.X (R:=ps))
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
local notation "atₑ" => (PowerSeries.coeff (R:=ps))

local notation "cz" => PowerSeries ℂ
local notation "zc" => (PowerSeries.C (R:=ℂ))
local notation "zx" => (PowerSeries.X (R:=ℂ))
local notation "atₓ" => (PowerSeries.coeff (R:=ℂ))
variable {b A B : ℂ} {p q : ℤ} {c : ℝ} {z f g : ps} {R : Graph}
variable {F H U : bk} {F' H' : cz} {n : ℕ}
open Finset

lemma Ready.sum (d : Route b z R) {ι} {s : Finset ι} {x : ι → ps}
    (w : ∀ i∈s, Ready R c p (x i)) : Ready R c p (∑ i∈s,x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero d
  | @insert a s h k =>
    rw [Finset.sum_insert h]
    exact add d (w _ (mem_insert_self _ _)) (k fun _=>w _ ∘ mem_insert_of_mem)

/-- Weighted leading limits of all coefficients through index n. -/
def Through (R : Graph) (c : ℝ) (n : ℕ) (p : ℤ) (F : bk) :=
  ∀ i : ℕ, i ≤ n → Ready R c (p+2*i) (atₑ i F)

namespace Through
lemma weaken (u : Through R c n p F) (e : p≤q) : Through R c n q F :=
  fun i h=>(u i h).weaken (by omega)

lemma shorten {j : ℕ} (u : Through R c n p F) (e : j≤n) : Through R c j p F :=
  fun i h=>u i (h.trans e)

variable (d : Route b z R)
include d

lemma mul (u : Through R c n p F) (v : Through R c n q H) : Through R c n (p+q) (F*H) := by
  intro i h
  rw [PowerSeries.coeff_mul]
  apply Ready.sum d
  intro t k
  have j := mem_antidiagonal.mp k
  exact ((u t.1 (by omega)).mul d (v t.2 (by omega))).weaken (by omega)

lemma add (u : Through R c n p F) (v : Through R c n p H) : Through R c n p (F+H) := by
  intro i h
  rw [map_add]
  exact (u i h).add d (v i h)

lemma sub (u : Through R c n p F) (v : Through R c n p H) : Through R c n p (F-H) := by
  intro i h
  rw [map_sub]
  exact (u i h).sub d (v i h)

lemma zero : Through R c n p 0 := fun _ _=>by rw [map_zero]; exact Ready.zero d

lemma constant (h : Ready R c p f) : Through R c n p (bc f) := by
  intro i _
  rw [PowerSeries.coeff_C]
  split
  · exact h.weaken (by omega)
  · exact Ready.zero d

lemma lit (x : ℝ) : Through R c n 0 (bc (pc x)) := constant d (Ready.cnst d x)

lemma one : Through R c n 0 1 := by simpa using (lit (n:=n) (c:=c) d 1)

lemma pow (u : Through R c n p F) (i : ℕ) : Through R c n (i*p) (F^i) := by
  induction i with
  | zero => simpa using (one (n:=n) (c:=c) d)
  | succ i h => rw [pow_succ,Nat.cast_succ,add_mul,one_mul]; exact h.mul d u

lemma sum {ι} {s : Finset ι} {x : ι → bk}
    (w : ∀ i∈s, Through R c n p (x i)) : Through R c n p (∑ i∈s,x i) := by
  intro i h
  rw [map_sum]
  exact Ready.sum d (fun j k=>w j k i h)

end Through

end Tide
