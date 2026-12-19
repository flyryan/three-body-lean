module

public import Inlet.Rate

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
def moment (m : ι→ℝ) (u : Row ι ℝ) (g : Profile) (α : ℂ) (J : Row ι ℂ)
    (N : ℕ) (i j : ι) : ℂ :=
  if tag m u i j=g then ↑(grav m u i j) * (mark m u α J i j)^N else 0

def expansion (m : ι→ℝ) (u : Row ι ℝ) (g : Profile) (α : ℂ) (J : Row ι ℂ)
    (A : ℂ) (i j : ι) : cz :=
  PowerSeries.mk fun N=>multiplier g α A N * moment m u g α J N i j

lemma Centre.apart (p : Centre g α) (e : chart m u i j=g) : j ≠ i := by
  rintro rfl
  subst g
  have k := p.at_root
  simp [Horizon.curve,chart,Sail.pairs,profile] at k

lemma simplify (s : Separate m I q v u) (t : j≠i) :
    ((-3*m j:ℝ):ℂ)*(↑(size2 u i j)*aeval α (Horizon.tangent g))*
      (Tide.number N*(↑(len (u j-u i))⁻¹*A)^5*
        ((2/tangent2 g α)*mark m u α J i j)^N) =
      multiplier g α A N*(↑(grav m u i j) * mark m u α J i j ^ N) := by
  have e := len_gap s t
  have u₀ : len (u j-u i)≠0 := by
    intro z
    rw [z,zero_pow (by decide)] at e
    exact (Chart.neq s t).ne e
  have v := Complex.ofReal_ne_zero.mpr u₀
  rw [←e,multiplier,grav,mul_pow]
  push_cast
  rw [mul_pow (2/tangent2 g α)]
  field_simp

lemma Chart.response (d : Route α (denom h) R) (p : Centre g α)
    (s : Separate m I q v u) (l : Chart q v Q W K)
    (o : ∀ i k, Signal R c 0 (drop (Q i k)) (zc (J i k)))
    (a : Scaled R c 1 (invr g) A) (i j : ι) :
    Signal R c 5 (rateMatrix m Q W K i j) (expansion m u g α J A i j) := by
  by_cases e : tag m u i j=g
  · have k : chart m u i j=g := e
    have t := p.apart k
    obtain ⟨F',w,v⟩ := l.strength d p s o a t k
    have r := l.rate_limit d p s w
    rw [product s i j t k,←map_mul] at r
    convert r using 1
    apply PowerSeries.ext
    intro N
    rw [expansion,PowerSeries.coeff_mk,PowerSeries.coeff_C_mul,v,moment,ite_eq_left e,simplify s t]
  have k : chart m u i j≠g := e
  convert l.off (c:=c) d p s k using 1
  apply PowerSeries.ext
  intro N
  rw [expansion,PowerSeries.coeff_mk,moment,ite_eq_right e,mul_zero,map_zero]

end Inlet
