module

public import Inlet.Ratio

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
variable {F' : cz}
variable (d : Route α (denom h) R) (p : Centre g α)
variable (s : Separate m I q v u) (l : Chart q v Q W K)
include d p s l

lemma Chart.radial_limit (i j : ι) :
    Signal R c 0 ((W j-W i) ⬝ᵥ (Q j-Q i))
      (zc (gap (embed u) i j ⬝ᵥ gap (Inlet.front m u α) i j)) := by
  rw [dotProduct,dotProduct,map_sum]
  apply Signal.sum d
  intro t _
  have a := (l.speed d p s (c:=c) j t).sub d (l.speed d p s i t)
  have v := (l.front d p s (c:=c) j t).sub d (l.front d p s i t)
  rw [←map_sub] at a v
  rw [map_mul]
  exact a.mul d v

lemma Chart.rate_limit (a : Signal R c 1 (K i j) F') :
    Signal R c 5 (rateMatrix m Q W K i j)
      (zc ((-3*m j:ℝ):ℂ)*(zc (gap (embed u) i j ⬝ᵥ gap (Inlet.front m u α) i j))*F'^5) := by
  have v := ((Signal.lit (c:=c) d (-3*m j)).mul d (l.radial_limit d p s i j)).mul d
    (a.pow d 5)
  simpa only [Nat.cast_ofNat,zero_add,mul_one,rateMatrix] using v

lemma Chart.off (e : chart m u i j≠g) :
    Signal R c 5 (rateMatrix m Q W K i j) 0 := by
  simpa using l.rate_limit d p s (c:=c) (l.regular d p s e)

lemma Chart.strength (o : ∀ i k, Signal R c 0 (drop (Q i k)) (zc (J i k)))
    (a : Scaled R c 1 (invr g) A) (t : j≠i) (e : chart m u i j=g) :
    ∃ F' : cz, Signal R c 1 (K i j) F' ∧ ∀ N : ℕ,
      atₓ N (F'^5) = Tide.number N*(↑(len (u j-u i))⁻¹*A)^5*
        ((2/tangent2 g α)*mark m u α J i j)^N := by
  have y : Scaled R c 1 (atₑ 0 (K i j)) (↑(len (u j-u i))⁻¹*A) := by
    rw [l.initialK s,e]
    simpa only [zero_add,Complex.ofReal_inv] using
      (Scaled.lit (c:=c) d (len (u j-u i))⁻¹).mul d a
  obtain ⟨F',j',q,v⟩ := (l.hit d p s o t e).root d (l.radii s i j t) y
  exact ⟨F',j',fun N=>by rw [Tide.weights v N,q,ratio]⟩

end Inlet
