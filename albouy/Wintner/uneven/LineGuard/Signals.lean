module

public import LineGuard.Trace
public import LineGuard.OrderFive

@[expose] public section
noncomputable section
namespace LineGuard
open Set Filter Topology Polynomial Horizon
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {n k : ℕ} {s : ps}
variable {ν t : ℝ}

open EqualStep Tilt Four Strait Beam
variable {m : Label→ℝ} {o i j : Label} {x y z : V ℝ}
  {q v : ℝ→Row Label ℝ} {u b : Row Label ℝ} {I : Set ℝ}
  {α β γ σ ρ δ c r t p : ℝ}

variable {j₂ j₃ : ℝ}
variable {l a w : ℝ} {P L N : Label→ps} {J : Label→Label→ps}

section
variable {R : Type} [Field R] (X T : Vec R) (M : Vec R →ₗ[R] Vec R)
  (H : Vec R → Vec R →ₗ[R] Vec R) (l₁ : R)

def bend := bracket X T (M T)
def knot := bracket X T (H T T)/8
def tangent := M T + l₁ • T
def ratio := (7*(tr M+l₁)+37*l₁)/60
def wave :=
    -bracket X T (tangent (H T T) M l₁)/96 +
      bracket X T (H T (tangent T M l₁))/20 +
      bracket X (tangent T M l₁) (H T T)/16
def obstruction := wave X T M H l₁ - ratio M l₁ * knot X T H
end

variable {X T : Vec ℝ}
local notation "M₀" => (gravity m X)
local notation "H₀" => (pair m X)
lemma tangent_translate (g : M₀ X=(-l) • X) :
    tangent (p • X + T) M₀ l=tangent T M₀ l := by
  rw [tangent,tangent,map_add,map_smul,g,smul_add]
  module

lemma bracket_same (X Y : Vec ℝ) : bracket X X Y=0 := by rw [bracket_anti,swapped,neg_zero]

lemma square_translate :
    H₀ (p • X+T) (p • X+T) = H₀ T T + (2*p) • M₀ T + p^2 • M₀ X := by
  rw [pair_add,pair_scale,unit_tilt,map_add,map_smul,map_add,map_smul,tilt_x]
  module

lemma wave_translate (g : M₀ X=(-l) • X) (u : X 0=0) (v : T 0=0) :
    wave X (p • X+T) M₀ H₀ l =
    wave X T M₀ H₀ l + ratio M₀ l*(p*bend X T M₀/4) := by
  rw [wave,wave,tangent_translate g,square_translate,pair_add,pair_scale,unit_tilt]
  simp only [tangent,map_add,map_smul,smul_add,bracket_add₂,bracket_add₃,
    bracket_scale₂,bracket_scale₃,bracket_same,swapped',g,swapped,
    twice g u v,bend,ratio]
  ring

end LineGuard
