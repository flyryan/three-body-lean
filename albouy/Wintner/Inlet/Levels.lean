module

public import Inlet.Bounds

@[expose] public section
noncomputable section
namespace Inlet
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding Ready grav pivot_dot lever_dot angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r : ℝ} {i j : ι}
open Sail
variable {g : Profile} {n : V ℝ}
open Shadow
open Tide Reef Foam

local notation "bk" => PowerSeries (PowerSeries ℝ)
local notation "bc" => (PowerSeries.C (R:=ps))
local notation "bx" => (PowerSeries.X (R:=ps))
local notation "atₑ" => (PowerSeries.coeff (R:=ps))
local notation "cz" => PowerSeries ℂ
local notation "zc" => (PowerSeries.C (R:=ℂ))
local notation "zx" => (PowerSeries.X (R:=ℂ))
local notation "atₓ" => (PowerSeries.coeff (R:=ℂ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
variable {Q W : Row ι bk} {K : ι→ι→bk} {C D : ι→bk} {c : ℝ} {R : Graph}
variable {α : ℂ} {h : Profile} {F H : bk}
lemma full_force {N : ℕ} (d : Route α (denom h) R) {M : ι→ι→bk}
    (l : ∀ i j, Through R c N 3 (M i j)) (q : ∀ i, Through R c N 0 (C i))
    (i : ι) : Through R c N 3 (sheet M C i) := by
  apply Through.sum d
  intro j _
  exact ((l _ _).mul d ((q _).sub d (q _))).weaken (by decide)

variable (d : Route α (denom h) R) (p : Centre g α)
variable (s : Separate m I q v u) (l : Chart q v Q W K)
include d p s l

lemma Chart.levels (c : ℝ) (n₁ : ℕ) (i : ι) (k : Idx) : Level R c (Q i k) (W i k) n₁ := by
  induction n₁ using Nat.strong_induction_on generalizing i k with
  | ind n ih =>
    cases n with
    | zero => exact Level.initial d (l.initialQ s _ _) (l.initialW s _ _)
    | succ n =>
      have t : Near R c n Q W := fun j a=>ih j (Nat.lt_succ_of_le a)
      exact (l.balance s _ _).step d p.nz (t _ le_rfl _ _)
        (full_force d (t.accel d p s l) (fun j=>t.pos j k) i)

lemma Chart.all (c : ℝ) (N : ℕ) : Near R c N Q W := fun i _=>l.levels d p s c i

lemma NormalChart.levels (o : Gives m q u b) (e : ∀ i,u i ⬝ᵥ z=r)
    (w : NormalChart q v z r C D) (c : ℝ) (n₁ : ℕ) (i : ι) : Level R c (C i) (D i) n₁ := by
  induction n₁ using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    cases n with
    | zero =>
      obtain ⟨a,y⟩ := w.initial s o e i
      exact Level.initial d (a:=0) (t:=0) (r:=b i ⬝ᵥ z) (by simpa using a) (by simpa using y)
    | succ n =>
      have t : ∀ i, Through R c n 0 (C i) :=
        fun i=>Level.through (W:=D i) fun j a=>ih j (Nat.lt_succ_of_le a) i
      exact (w.balance s o e l i).step d p.nz (ih _ (Nat.lt_succ_self _) i)
        (full_force d ((l.all d p s c n).accel d p s l) t i)

end Inlet
