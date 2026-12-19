module

public import Inlet.Centre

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
lemma branch_eq {k : Profile} (t : BranchOK k) : poly k * invr k ^ 2=1 := by
  rw [←t.square,←mul_pow,t.inverse,one_pow]

variable (d : Route α (denom h) R) (p : Centre g α)
include d
lemma receives {k : Profile} (t : BranchOK k) : Dom R (invr k) :=
  (d.stack _ (reciprocal t).pack).imp fun _ x=>x.1

include p

lemma special (t : BranchOK g) :
    ∃ A : ℂ, A≠0 ∧ tangent2 g α * A^2=1 ∧ ∀ c : ℝ, Scaled R c 1 (invr g) A := by
  obtain ⟨A,j,v,a,m,y⟩ := inverse_root d (receives d t) (branch_eq t)
    (p:=1) (by simpa using curve_lead d p 0) p.slope
  refine ⟨_,j,v,fun c=>⟨a,m,?_⟩⟩
  exact y.of_eq ((d.root m (reciprocal t).pack c).symm)

lemma regular {k : Profile} (t : BranchOK k) (i : k≠g) :
    Ready R c 0 (invr k) := by
  obtain ⟨A,_,_,j⟩ := inverse_root d (receives d t) (branch_eq t)
    (p:=0) (by simpa using curve_val d k c) (p.regular i)
  exact j.ready

lemma bound {k : Profile} (t : BranchOK k) : Ready R c 1 (invr k) := by
  by_cases i : k=g
  · subst k
    obtain ⟨_,_,_,e⟩ := special d p t
    exact (e c).ready
  exact (regular d p t i).weaken (by decide)

lemma Chart.first_inv (s : Separate m I q v u) (l : Chart q v Q W K) (i j : ι) :
    Ready R c 1 (atₑ 0 (K i j)) := by
  rw [l.initialK s i j]
  exact (bound d p (Sail.expect s i j).1).smul d (Ready.cnst d _)

end Inlet
