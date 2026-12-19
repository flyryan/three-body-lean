module

public import Inlet.Trace
public import Wake.Deck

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
def ray (X : ι→ℝ) (i : ι) := zc (X i)
def track (m : ι→ℝ) (u : Row ι ℝ) (α : ℂ) (x : V ℝ) (i : ι) :=
  zc ((angle u x i:ℂ)-α*(angle (Four.force m u) x i : ℂ))

variable (d : Route α (denom h) R) (p : Centre g α)
variable (s : Separate m I q v u) (l : Chart q v Q W K)
include d p s l

lemma Chart.pos_axis (x : V ℝ) : Lit R c 0 (column Q x) (track m u α x) := by
  have r (i : ι) : Lit R c 0 (Q i) (fun j=>zc (Inlet.front m u α i j)) :=
    l.front d p s i
  have b : Lit R c 0 (fun j=>bc (pc (x j))) (fun j=>zc (x j)) :=
    fun j=>Signal.lit d _
  intro i
  have w := (r i).dot d b
  unfold track column
  convert w using 1 <;> try rfl
  simp only [angle,Matrix.vec3_dotProduct,Inlet.front,embed,cast,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul,map_add,map_sub,map_mul]
  ring

lemma Chart.vel_axis (x : V ℝ) : Lit R c 0 (column W x) (ray (angle u x)) := by
  have r (i : ι) : Lit R c 0 (W i) (fun j=>zc (embed u i j)) :=
    l.speed d p s i
  have b : Lit R c 0 (fun j=>bc (pc (x j))) (fun j=>zc (x j)) :=
    fun j=>Signal.lit d _
  intro i
  convert (r i).dot d b using 1 <;> try rfl
  simp only [ray,angle,Matrix.vec3_dotProduct,embed,cast,Complex.ofReal_add,Complex.ofReal_mul,map_add,map_mul]

lemma Chart.matrix : ∃ U : ι→ι→cz, ∀ i j, Signal R c 3 (forceMatrix m K i j) (U i j) := by
  choose U w using fun i j=>Ready.collect (fun n=>(l.all d p s c n).accel d p s l i j)
  exact ⟨U,w⟩

omit d p s l in
lemma line_without_zero (p : Centre g α) (a : ℝ) : zc (1-α*a) ≠ 0 := by
  intro f
  have h := congrArg (atₓ 0) f
  simp at h
  have e := sub_eq_zero.mp h
  have j := congrArg Complex.im e
  simp [p.im] at j
  simp [j] at e

omit d p s l in
lemma drift (α : ℂ) (y : V ℝ) (w : ∀ i j,angle (Four.force m u) y i-angle (Four.force m u) y j=
      a*(angle u y i-angle u y j)) (i j : ι) :
    track m u α y i-track m u α y j = zc (1-α*a)*(ray (angle u y) i-ray (angle u y) j) := by
  unfold track ray
  rw [←map_sub,←map_sub,←map_mul]
  congr 1
  have e := congrArg Complex.ofReal (w i j)
  push_cast at e
  linear_combination -α*e

end Inlet
