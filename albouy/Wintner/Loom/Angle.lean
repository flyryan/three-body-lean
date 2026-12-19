module

public import Loom.Fair

@[expose] public section
noncomputable section
namespace Loom
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding grav pivot_dot lever_dot angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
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
local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {g : Profile} {n : V ℝ}
open Shadow
open Ridge
variable {L : Grid ι} {k a : ℝ} {h : Profile} {W : Row ι ℝ} {Z : ι→ℝ}

open Wake
variable {P : ι→ι→ℝ} {T : ι→ℝ}

def N (m : ι→ℝ) (u : Row ι ℝ) (x y : V ℝ) (g : Profile) :=
  fun i j=>if tag m u i j=g then
    (angle u x j-angle u x i)*(angle u y j-angle u y i)/len (u j-u i)^5 else 0

lemma alternate (m : ι→ℝ) (u : Row ι ℝ) (x y : V ℝ) (g : Profile) : even (N m u x y g) := by
  intro i j
  simp only [N, tag_flip m u i j,len_sub (u j) (u i)]
  rw [←neg_sub (angle u x i) (angle u x j),←neg_sub (angle u y i) (angle u y j),neg_mul_neg]

def portionY (a k : ℝ) (h : Profile) := (h.1+a)/(a-k)

variable (p : Wake.Deck m u b L x y z k a)
include p

lemma sizeY (i j : ι) : (angle u y j-angle u y i)^2 =
    portionY a k (tag m u i j)*len (u j-u i)^2 := by
  rw [portionY,div_mul_eq_mul_div,eq_div_iff (sub_ne_zero.mpr p.distinct),mul_comm]
  exact (p.rise i j).symm

lemma sizeX (i j : ι) : (angle u x j-angle u x i)^2 =
    (1-portionY a k (tag m u i j))*len (u j-u i)^2 := by
  rw [sub_mul,one_mul,←sizeY p,len_sq,(p.norms i j).1,add_sub_cancel_right]

end Loom
