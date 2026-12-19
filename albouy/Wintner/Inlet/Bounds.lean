module

public import Inlet.Distance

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
variable (d : Route α (denom h) R) (p : Centre g α)
variable (s : Separate m I q v u) (l : Chart q v Q W K)
include d p s l

lemma Chart.selected (t : j≠i) (e : chart m u i j=g) :
    Scaled R c (-2) (atₑ 0 (distance Q i j)) (↑((u j-u i) ⬝ᵥ (u j-u i))*tangent2 g α) := by
  rw [l.initialDistance s t,e]
  simpa only [zero_add] using (Scaled.lit d ((u j-u i) ⬝ᵥ (u j-u i))).mul d (curve_lead d p c)

variable {N : ℕ}

lemma Near.singular (r : Near R c N Q W) (t : j≠i) (e : chart m u i j=g) :
    Through R c N (-2) (distance Q i j) := by
  intro k j'
  cases k with
  | zero => simpa using (l.selected d p s (c:=c) t e).ready
  | succ k =>
    have a : N≠0 := by omega
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a
    rw [divide,map_add,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_C]
    simp only [Nat.succ_ne_zero,ite_false,zero_add]
    exact (r.remainder d i j k (by omega)).weaken (by omega)

lemma Near.inv_bound (r : Near R c N Q W) (i j : ι) : Through R c N 1 (K i j) := by
  by_cases t : j=i
  · rw [t,l.diagonal]
    exact Through.zero d
  by_cases e : chart m u i j=g
  · exact Through.root d (r.singular d p s l t e) (l.radii s i j t) (l.first_inv d p s _ _)
  have a : Ready R c 0 (atₑ 0 (K i j)) := by
    rw [l.initialK s]
    exact (regular d p (Sail.expect s i j).1 e).smul d (Ready.cnst d _)
  apply Through.weaken (p:=0) _ (by decide)
  apply Through.root d _ (l.radii s i j t) a
  simpa using r.ordinary d i j

lemma Near.accel (r : Near R c N Q W) (i j : ι) : Through R c N 3 (forceMatrix m K i j) := by
  have v := (Through.lit d (m j)).mul d ((r.inv_bound d p s l i j).pow d 3)
  simpa only [Nat.cast_ofNat,mul_one,zero_add,forceMatrix] using v

end Inlet
