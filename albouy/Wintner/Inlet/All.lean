module

public import Inlet.Readout

@[expose] public section
noncomputable section
namespace Inlet
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding cut Ready grav pivot_dot lever_dot angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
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
variable {c₁ c₂ c₃ : ℤ}
local notation "ve" => (V bk)
local notation "vz" => (V cz)
variable {L : Grid ι} {k a : ℝ}
open Wake
/-- The weighted fourth-order condition gives all moments, simultaneously
    for every real value of the one free primitive. -/
theorem moments (s : Separate m I q v u) (o : Gives m q u b) (t : ∀ᶠ t in atTop,leanOn (q t))
    (w : Deck m u b L x y z k a) (p : Centre g α) (i : BranchOK g) (j : Badge h) :
    ∃ J : Row ι ℂ, ∀ (c : ℝ) (σ : Label→ι) (N : ℕ),
      tri (cut σ (cast (angle u x))) (cut σ (cast (angle u y)))
        (cut σ (sheet (moment m u g α (variation J m u h c) N) (cast (angle u y))))=0 := by
  obtain ⟨Q,W,K,l⟩ := from_escape s
  have e : ∀ i,u i ⬝ᵥ z = u L.o ⬝ᵥ z := by
    intro i
    rw [←sub_eq_zero,←sub_dotProduct,w.flat]
  obtain ⟨C,D,n⟩ := from_normal s o e
  obtain ⟨R,d⟩ := Reef.route α (denominator j.valid) (nz j.valid)
  obtain ⟨A,a₁,_,r⟩ := special d p i
  obtain ⟨J,x₁⟩ := l.offset d p s j
  exact ⟨J,fun c σ N=>readout p a₁ (l.trace d p s o w e n t (x₁ c) (r c) σ) N⟩

end Inlet
