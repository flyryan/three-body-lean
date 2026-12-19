module

public import Shoal.Angle

@[expose] public section
noncomputable section
namespace Shoal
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
open Inlet
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
variable {f w t : ps} {p : ℤ}
def dyeFactor (a : ℝ) (g : Profile) := invr g^3*(1-pc a*px)

/-- Each bin contributes the same scalar function times its constant force on
    the coordinate of the velocity diagram. -/
lemma project_bins (m : ι→ℝ) (u : Row ι ℝ)
    (h : ∀ i j,angle (Four.force m u) x i-angle (Four.force m u) x j=
      a*(angle u x i-angle u x j)) (i : ι) :
    sheet (predicted m u) (shifted m u x) i=
    ∑ g∈bins m u, dyeFactor a g * pc (rows m u g (angle u x) i) := by
  have e (i j : ι) :
      shifted m u x j-shifted m u x i=(1-pc a*px)*pc (angle u x j-angle u x i) := by
    simp only [shifted,col,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    have h' := congrArg pc (h j i)
    rw [map_sub,map_mul,map_sub] at h'
    rw [map_sub]
    linear_combination -px*h'
  simp only [sheet,rows,actOn,sliceSum,map_sum,mul_sum,e,oneBin]
  rw [sum_comm (s:=bins m u)]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single_of_mem (tag m u i j) (tagged m u i j)]
  · simp only [ite_true,predicted,dyeFactor,interaction,grav,map_mul]
    rw [show chart m u i j=tag m u i j from rfl]
    ring
  intro g _ z
  simp [Ne.symm z]

def Paired {A : Type} [CommRing A] [Algebra ℝ A] (X : ι→ℝ) (Y : ι→A)
    (m : ι→ℝ) (u : Row ι ℝ) :=
  ∀ (i j p q : ι) (r : ℝ), (∀ g∈bins m u,
    rows m u g X i-rows m u g X j=r*(rows m u g X p-rows m u g X q)) →
      Y i-Y j=algebraMap ℝ A r*(Y p-Y q)

lemma blend (m : ι→ℝ) (u : Row ι ℝ)
    (h : ∀ i j,angle (Four.force m u) x i-angle (Four.force m u) x j=
      a*(angle u x i-angle u x j)) :
    Paired (angle u x) (sheet (predicted m u) (shifted m u x)) m u := by
  intro i j p q r w
  simp only [project_bins m u h,←sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro g e
  rw [←mul_sub,←map_sub,w g e,map_mul,map_sub,←mul_sub]
  rw [show algebraMap ℝ ps r=pc r from rfl]
  ring

end Shoal
