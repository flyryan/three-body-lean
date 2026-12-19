module

public import Inlet.Sight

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
omit [Fintype ι] in
lemma constant_tri (X Y : ι→ℝ) (Z : ι→cz) (σ : Label→ι) (N : ℕ) :
    atₓ N (tri (cut σ (ray X)) (cut σ (ray Y)) (cut σ Z)) =
      tri (cut σ (cast X)) (cut σ (cast Y)) (cut σ (fun i=>atₓ N (Z i))) := by
  simp only [tri,Matrix.vec3_dotProduct,cross_apply,Matrix.cons_val,Beam.cut,ray,cast,
    ←map_sub (zc),map_add,map_sub (atₓ N),PowerSeries.coeff_C_mul]

lemma moment_coeff (Y : ι→ℝ) (i : ι) (N : ℕ) :
    atₓ N (sheet (expansion m u g α J A) (ray Y) i) =
      multiplier g α A N * sheet (moment m u g α J N) (cast Y) i := by
  simp only [sheet,ray,cast,map_sum,←map_sub (zc),PowerSeries.coeff_mul_C,expansion,
    PowerSeries.coeff_mk,mul_sum,mul_assoc]

lemma readout (p : Centre g α) (a : A≠0)
    (j : tri (cut σ (ray X)) (cut σ (ray Y))
      (cut σ (sheet (expansion m u g α J A) (ray Y)))=0) (N : ℕ) :
    tri (cut σ (cast X)) (cut σ (cast Y))
      (cut σ (sheet (moment m u g α J N) (cast Y)))=0 := by
  have t := congrArg (atₓ N) j
  rw [constant_tri,map_zero] at t
  have e : (fun i=>atₓ N (sheet (expansion m u g α J A) (ray Y) i))=
      multiplier g α A N • sheet (moment m u g α J N) (cast Y) :=
    funext fun i=>moment_coeff Y i N
  rw [e,cut_scale,tri_mul₃] at t
  exact (mul_eq_zero.mp t).resolve_left (multiplier_live p a N)

end Inlet
