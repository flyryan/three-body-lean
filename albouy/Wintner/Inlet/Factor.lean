module

public import Inlet.Leading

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
variable {J : Row ι ℂ} {A B : ℂ} {N : ℕ}
def gap {K : Type} [CommRing K] (J : Row ι K) (i j : ι) := J j-J i
def size2 (u : Row ι ℝ) (i j : ι) := gap u i j ⬝ᵥ gap u i j
def mark (m : ι→ℝ) (u : Row ι ℝ) (α : ℂ) (J : Row ι ℂ) (i j : ι) : ℂ :=
  (gap (front m u α) i j ⬝ᵥ gap J i j) / ↑(size2 u i j)

lemma Chart.neq (s : Separate m I q v u) (t : j≠i) : 0<size2 u i j :=
  dot_pos (sub_ne_zero.mpr (s.away j i t))

lemma len_gap (s : Separate m I q v u) (t : j≠i) :
    (len (u j-u i))^2=size2 u i j := by
  rw [len,root_real]
  exact Real.sq_sqrt (Chart.neq s t).le

variable (d : Route α (denom h) R) (p : Centre g α)
variable (s : Separate m I q v u) (l : Chart q v Q W K)
include d p s l

lemma Chart.regular (e : chart m u i j≠g) :
    Signal R c 1 (K i j) 0 := by
  by_cases y : j=i
  · rw [y,l.diagonal]
    exact Signal.zero d
  have a : Ready R c 0 (atₑ 0 (K i j)) := by
    rw [l.initialK s]
    exact (Inlet.regular d p (Sail.expect s i j).1 e).smul d (Ready.cnst d _)
  have v (n : ℕ) : Through R c n 0 (K i j) := by
    apply Through.root d _ (l.radii s i j y) a
    simpa using (l.all d p s c n).ordinary d i j
  obtain ⟨F,t⟩ := Ready.collect v
  exact t.bump (by decide)

lemma Chart.fluct (o : ∀ i k, Signal R c 0 (drop (Q i k)) (zc (J i k))) (i j : ι) :
    Signal R c 0 (other Q i j) (zc (2*(gap (Inlet.front m u α) i j ⬝ᵥ gap J i j))) := by
  unfold other
  rw [dotProduct,Finset.mul_sum,map_sum]
  apply Signal.sum d
  intro k _
  have x := (l.front d p s (c:=c) j k).sub d (l.front d p s i k)
  have y := (o j k).sub d (o i k)
  have eq : drop (Q j k)-drop (Q i k)=drop (Q j k-Q i k) := by
    apply PowerSeries.ext
    intro n
    rw [map_sub,drop_coeff,drop_coeff,drop_coeff,map_sub]
  rw [←map_sub] at x
  rw [eq,←map_sub] at y
  rw [←mul_assoc]
  exact x.change d y

lemma Chart.hit (o : ∀ i k, Signal R c 0 (drop (Q i k)) (zc (J i k))) (t : j≠i)
    (e : chart m u i j=g) :
    Signal R c (-2) (distance Q i j) (Tide.line (↑(size2 u i j)*tangent2 g α)
      (2*(gap (Inlet.front m u α) i j ⬝ᵥ gap J i j))) := by
  rw [divide,Tide.line,mul_comm (zc _) zx]
  exact (Signal.constant d (l.selected d p s t e)).add d ((l.fluct d p s o i j).shift d)

end Inlet
