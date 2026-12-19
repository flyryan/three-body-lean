module

public import Tide.Through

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

/-- Formal leading response to scaling ε=ηu² near the selected pole. -/
def Signal (R : Graph) (c : ℝ) (p : ℤ) (F : bk) (F' : cz) :=
  ∀ i : ℕ, Scaled R c (p+2*i) (atₑ i F) (atₓ i F')

namespace Signal
lemma through (u : Signal R c p F F') : Through R c n p F := fun i _=>(u i).ready

lemma bump (u : Signal R c p F F') (e : p<q) : Signal R c q F 0 :=
  fun i=>by rw [map_zero]; exact (u i).bump (by omega)

variable (d : Route b z R)
include d

lemma unique (u : Signal R c p F F') (v : Signal R c p F H') : F'=H' := by
  ext n
  exact (u n).unique d (v n)

lemma mul (u : Signal R c p F F') (v : Signal R c q H H') : Signal R c (p+q) (F*H) (F'*H') := by
  intro i
  rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul]
  apply Scaled.sum d
  intro t k
  have j := mem_antidiagonal.mp k
  rw [show p+q+2*i=p+2*t.1+(q+2*t.2) by omega]
  exact (u _).mul d (v _)

lemma add (u : Signal R c p F F') (v : Signal R c p H H') : Signal R c p (F+H) (F'+H') := by
  intro i
  rw [map_add,map_add]
  exact (u i).add d (v i)

lemma sub (u : Signal R c p F F') (v : Signal R c p H H') : Signal R c p (F-H) (F'-H') := by
  intro i
  rw [map_sub,map_sub]
  exact (u i).sub d (v i)

lemma zero : Signal R c p 0 0 := fun _=>by rw [map_zero,map_zero];exact Scaled.zero d

lemma constant (h : Scaled R c p f A) : Signal R c p (bc f) (zc A) := by
  intro i
  rw [PowerSeries.coeff_C,PowerSeries.coeff_C]
  split
  · subst i
    simpa using h
  · exact Scaled.zero d

lemma lit (x : ℝ) : Signal R c 0 (bc (pc x)) (zc x) := constant d (Scaled.lit d x)

lemma one : Signal R c 0 1 1 := by simpa using (lit (c:=c) d 1)

lemma pow (u : Signal R c p F F') (i : ℕ) : Signal R c (i*p) (F^i) (F'^i) := by
  induction i with
  | zero => simpa using (one (c:=c) d)
  | succ i h => rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]; exact h.mul d u

lemma sum {ι} {s : Finset ι} {x : ι → bk} {y : ι → cz}
    (w : ∀ i∈s, Signal R c p (x i) (y i)) : Signal R c p (∑ i∈s,x i) (∑ i∈s,y i) := by
  intro i
  rw [map_sum,map_sum]
  exact Scaled.sum d (fun j k=>w j k i)

lemma variableX : Signal R c (-2) bx zx := by
  intro i
  rw [PowerSeries.coeff_X,PowerSeries.coeff_X]
  split
  · subst i
    norm_num
    exact Scaled.one d
  · exact Scaled.zero d

lemma shift (u : Signal R c p F F') : Signal R c (p-2) (bx*F) (zx*F') := by
  rw [show p-2=(-2)+p by omega]
  exact (variableX d).mul d u

lemma inject (u : Signal R c p 0 F') : F'=0 := u.unique d (zero d)

end Signal

end Tide
