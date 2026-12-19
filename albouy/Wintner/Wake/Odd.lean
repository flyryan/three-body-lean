module

public import Wake.Companion

@[expose] public section
noncomputable section
namespace Wake
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding grav pivot_dot lever_dot angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
open Sail
local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {g : Profile} {n : V ℝ}
open Shadow
open Ridge
variable {L : Grid ι} {k a : ℝ} {h : Profile} {W : Row ι ℝ} {Z : ι→ℝ}


open Foam

lemma marked (S : Finset Profile) {z : ps} {u v : Profile→ps}
    (k : ∀ i∈S, Mark z (u i) (v i)) : Mark z (∑ i∈S,u i) (∑ i∈S,v i) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact Mark.zero _
  | @insert i s h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h]
    exact (k i (Finset.mem_insert_self _ _)).add (ih fun j q => k j (Finset.mem_insert_of_mem q))

lemma isolate_odd (S : Finset Profile) (f : Profile→Polynomial ℝ) (n : ℕ)
    (v : ∀ j∈S, BranchOK j) (w : ∑ j∈S, (f j : ps)*invr j^(2*n+1)=0)
    (c : g∈S) (h : mixed g) : f g=0 := by
  have o : Badge g := ⟨h,v g c⟩
  have t : Mark (denom g) (∑ j∈S,(f j : ps)*invr j^(2*n+1))
      (∑ j∈S, if j=g then (f j : ps)*invr j^(2*n+1) else 0) := by
    apply marked
    intro j r
    have p : QuotientGerm ((invr j)^2) := by
      rw [sq]; exact reciprocal (v j r)
    have b : QuotientGerm (((invr j)^2) ^ n) := by
      clear w
      induction n with
      | zero => rw [pow_zero]; exact qone
      | succ n ih => rw [pow_succ]; exact ih.mul p
    have y := (o.read (v j r)).scale ((qpoly (f j)).mul b)
    rw [pow_succ,pow_mul,←mul_assoc]
    split
    next l => rw [ite_eq_left l] at y; exact y
    next l => rw [ite_eq_right l,mul_zero] at y; exact y
  rw [w,Finset.sum_ite_eq' S g,ite_eq_left c] at t
  have l := t.unique (Mark.zero _) (denominator o.valid) (nz o.valid)
  by_contra k
  have j : invr g≠0 := by
    intro a
    have q := o.valid.inverse
    rw [a,mul_zero] at q; exact zero_ne_one q
  exact mul_ne_zero (poly_ne k) (pow_ne_zero _ j) l

end Wake
