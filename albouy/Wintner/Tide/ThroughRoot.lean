module

public import Tide.Differential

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
local notation "der" => (PowerSeries.derivative (R:=ps))
local notation "derZ" => (PowerSeries.derivative (R:=ℂ))
open Finset
variable (d : Route b z R)
include d

lemma Through.edge (k : Through R c n (-2*p) F) (v : Through R c n p H)
    (w : Ready R c (-2*p+(p+2)+2*n) (atₑ n (F*der H))) :
    Ready R c (-2*p+(p+2)+2*n) (atₑ 0 F * atₑ n (der H)) := by
  let i := (0,n)
  have j : i ∈ antidiagonal n := mem_antidiagonal.mpr (zero_add _)
  rw [PowerSeries.coeff_mul,←add_sum_erase _ _ j] at w
  let X (t : ℕ×ℕ) := atₑ t.1 F * atₑ t.2 (der H)
  have r : Ready R c (-2*p+(p+2)+2*n) (∑ t∈(antidiagonal n).erase i,X t) := by
    apply Ready.sum d
    intro t h
    have o : t.1+t.2=n := mem_antidiagonal.mp (mem_of_mem_erase h)
    have l : t.1≠0 := by
      intro e
      exact (ne_of_mem_erase h) (Prod.ext e (by dsimp [i];omega))
    exact ((k _ (by omega : t.1≤n)).mul d
      (forward d (v _ (by omega : t.2+1≤n)))).weaken (by omega)
  simpa only [i,X,add_sub_cancel_right] using w.sub d r

lemma Through.root (k : Through R c n (-2*p) F) (e : F*H^2=1)
    (b : Ready R c p (atₑ 0 H)) : Through R c n p H := by
  induction n with
  | zero =>
    intro i l
    obtain rfl := Nat.eq_zero_of_le_zero l
    simpa using b
  | succ n ih =>
    have j := ih (k.shorten (Nat.le_succ n))
    intro i l
    rcases l.eq_or_lt with rfl|lt
    · have w : Ready R c (-2*p+2+p+2*n) (atₑ n (der F*H)) :=
        ((k.derivative d).mul d j) _ le_rfl
      have t := w.neg d
      rw [←map_neg,←link e,map_add] at t
      have a := (k.shorten (Nat.le_succ n)).edge d j
        ((t.half d).weaken (by omega))
      have u := a.mul d (b.pow d 2)
      rw [mul_right_comm,top_zero e,one_mul] at u
      exact backward d (u.weaken (by omega))
    exact j _ (Nat.le_of_lt_succ lt)

end Tide
