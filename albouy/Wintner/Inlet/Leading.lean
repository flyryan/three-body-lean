module

public import Inlet.Levels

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
def cast {ι : Type} (U : ι→ℝ) (i : ι) : ℂ := U i
def embed (u : Row ι ℝ) : Row ι ℂ := fun i=>cast (u i)
def front (m : ι→ℝ) (u : Row ι ℝ) (α : ℂ) : Row ι ℂ :=
  embed u-α • embed (Four.force m u)
def variation (J : Row ι ℂ) (m : ι→ℝ) (u : Row ι ℝ) (h : Profile) (c : ℝ) : Row ι ℂ :=
  J+(c:ℂ) • embed (dye m u h)

variable (d : Route α (denom h) R) (p : Centre g α)
variable (s : Separate m I q v u) (l : Chart q v Q W K)
include d p s l

lemma Chart.front (i : ι) (k : Idx) :
    Signal R c 0 (Q i k) (zc (Inlet.front m u α i k)) := by
  apply Level.position (W:=W i k) (fun n=>l.levels d p s c n i k)
  rw [l.initialQ s]
  simpa only [zero_add,Inlet.front,embed,cast,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] using
    (Scaled.lit (c:=c) d (u i k)).sub d
      ((Scaled.ind d).mul d (Scaled.lit d (Four.force m u i k)))

lemma Chart.speed (i : ι) (k : Idx) : Signal R c 0 (W i k) (zc (embed u i k)) := by
  apply Level.velocity (Q:=Q i k) (fun n=>l.levels d p s c n i k)
  rw [l.initialW s]
  exact Scaled.lit d _

lemma Chart.offset (t : Badge h) :
    ∃ J : Row ι ℂ, ∀ (c : ℝ) (i : ι) (k : Idx),
      Signal R c 0 (drop (Q i k)) (zc (variation J m u h c i k)) := by
  choose J w using fun i k=>(l.levels d p s 0 1 i k).first
  refine ⟨J,fun c i k=>?_⟩
  apply Level.offset (W:=W i k) (fun n=>l.levels d p s c n i k)
  exact (w i k).slide d (l.impulse s t i k) c

namespace NormalChart
variable (o : Gives m q u b) (e : ∀ i,u i ⬝ᵥ z=r) (a : NormalChart q v z r C D)
include o e a

lemma front (i : ι) : Signal R c 0 (C i) (zc ↑(b i ⬝ᵥ z)) := by
  apply Level.position (W:=D i) (fun n=>a.levels d p s l o e c n i)
  rw [(a.initial s o e i).1]
  exact Scaled.lit d _

lemma speed (i : ι) : Signal R c 0 (D i) 0 := by
  rw [←map_zero (zc)]
  apply Level.velocity (Q:=C i) (fun n=>a.levels d p s l o e c n i)
  rw [(a.initial s o e i).2]
  exact Scaled.zero d
end NormalChart

end Inlet
