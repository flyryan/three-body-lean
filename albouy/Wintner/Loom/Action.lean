module

public import Loom.Angle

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

lemma cancel_square {A B c d : ℝ} (v : A^2=c*d^2) :
    (A*B/d^5)*A=c*d⁻¹^3*B := by
  rw [show (A*B/d^5)*A=A^2/d^5*B by ring,v]
  rcases eq_or_ne d 0 with rfl|f
  · norm_num
  field_simp

variable (p : Wake.Deck m u b L x y z k a)
include p

lemma N_x (g : Profile) (i : ι) :
    flow m (N m u x y g) (angle u x) i=
      (1-portionY a k g)*rows m u g (angle u y) i := by
  simp only [flow,N,rows,actOn,sliceSum,oneBin,interaction,mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : tag m u i j=g
  · subst g
    simp only [ite_true]
    rw [mul_assoc (m j),cancel_square (sizeX p i j)]
    ring
  simp [h]

lemma N_y (g : Profile) (i : ι) :
    flow m (N m u x y g) (angle u y) i=
      portionY a k g*rows m u g (angle u x) i := by
  simp only [flow,N,rows,actOn,sliceSum,oneBin,interaction,mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : tag m u i j=g
  · subst g
    simp only [ite_true]
    rw [mul_assoc (m j),mul_comm (angle u x j-angle u x i),cancel_square (sizeY p i j)]
    ring
  simp [h]

end Loom
