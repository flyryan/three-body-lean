module

public import Inlet.Bearing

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
lemma Chart.trace (d : Route α (denom h) R) (p : Centre g α)
    (s : Separate m I q v u) (l : Chart q v Q W K)
    (o : Gives m q u b) (w : Deck m u b L x y z k a)
    (e : ∀ i,u i ⬝ᵥ z=r) (n : NormalChart q v z r C D) (t : ∀ᶠ t in atTop,leanOn (q t))
    (j : ∀ i k, Signal R c 0 (drop (Q i k)) (zc (J i k)))
    (a₁ : Scaled R c 1 (invr g) A) (σ : Label→ι) :
    tri (cut σ (ray (angle u x))) (cut σ (ray (angle u y)))
      (cut σ (sheet (expansion m u g α J A) (ray (angle u y))))=0 := by
  obtain ⟨U,v'⟩ := l.matrix d p s (c:=c)
  have f : Lit R c 0 C (ray (angle b z)) := n.front d p s l o e
  have f' : Lit R c 0 D 0 := n.speed d p s l o e
  have i := leading_law d (l.pos_axis d p s x) (l.pos_axis d p s y) f
    (l.vel_axis d p s x) (l.vel_axis d p s y) f' v' (l.response d p s j a₁) (l.law n s t x y σ)
  refine isolate i (Inlet.drift (a:=a) α x ?_) (Inlet.drift (a:=k) α y ?_) ?_ rfl
    (line_without_zero p a)
  · intro i j
    simpa only [zero_mul,add_zero] using w.first i j
  · intro i j
    simpa only [zero_mul,zero_add] using w.rate i j
  · intro i j
    unfold ray
    rw [←map_sub,←map_sub,←Complex.ofReal_sub,←Complex.ofReal_sub,w.tilt]

end Inlet
