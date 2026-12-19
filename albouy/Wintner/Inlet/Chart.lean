module

public import Tide.Impulse
public import Foam.Law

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
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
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
/-- Coordinate series of the positions, velocities and inverse distances,
all taken at the actual trajectory and with positions divided by t. -/
structure Chart (q v : ℝ → Row ι ℝ) (Q W : Row ι bk) (K : ι → ι → bk) : Prop where
  pos (i : ι) (j : Idx) : Read (fun t=>atScale q t i j) (Q i j)
  vel (i : ι) (j : Idx) : Read (fun t=>v t i j) (W i j)
  inv (i j : ι) : Read (fun t=>(len (atScale q t j-atScale q t i))⁻¹) (K i j)

structure NormalChart (q v : ℝ → Row ι ℝ) (z : V ℝ) (r : ℝ) (C D : ι → bk) : Prop where
  pos (i : ι) : Read (height q z r i) (C i)
  vel (i : ι) : Read (fun t=>t*vert v z r i t) (D i)

lemma from_escape (s : Separate m I q v u) : ∃ Q W K, Chart q v Q W K := by
  choose Q a using fun i j=> Read.of_full (Sail.vector s i j).full
  choose W b using fun i j=> Read.of_full (s.speed i j).full
  choose K c using fun i j=> Read.of_full (Sail.expect s i j).2.full
  exact ⟨Q,W,K,a,b,c⟩

lemma from_normal (s : Separate m I q v u) (l : Gives m q u b) (e : ∀ i,u i ⬝ᵥ z=r) :
    ∃ C D, NormalChart q v z r C D := by
  choose C a using fun i=>Read.of_full (s.normal_head l e i).full
  choose D b using fun i=>Read.of_full (s.normal_speed l e i).full
  exact ⟨C,D,a,b⟩

def forceMatrix (m : ι → ℝ) (K : ι → ι → bk) (i j : ι) :=
  bc (pc (m j))*(K i j)^3

def rateMatrix (m : ι → ℝ) (Q W : Row ι bk) (K : ι → ι → bk) (i j : ι) :=
  bc (pc (-3*m j))*((W j-W i) ⬝ᵥ (Q j-Q i))*(K i j)^5

def distance (Q : Row ι bk) (i j : ι) := (Q j-Q i) ⬝ᵥ (Q j-Q i)

end Inlet
