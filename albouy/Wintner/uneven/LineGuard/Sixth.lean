module

public import LineGuard.Fifth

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

namespace Ledger
variable (pg : Ledger m j₂ j₃ l a β δ t p w J P L N)
include pg
local notation "X₀" => (sites j₂ j₃)
local notation "T₀" => (shape δ t)

local notation "M₀" => (gravity m X₀)
local notation "H₀" => (pair m X₀)
local notation "Y₀" => (p • X₀ + T₀)
local notation "B₀" => (bend X₀ T₀ M₀)
local notation "J₀" => (knot X₀ T₀ H₀)

local notation "F₂" => (act m (coeffEdge J 2))

lemma force_flat (e : β=0) :
    F₂ X₀=(-3/2:ℝ) • (H₀ Y₀ Y₀ + w • M₀ X₀) := by
  rw [pg.force_two,pg.p2,square_translate,e]
  simp only [mul_zero,zero_mul,zero_div,zero_smul,add_zero,map_zero]
  module

lemma tail_flat (g : Balanced m j₂ j₃ l) (e : β=0) :
    rowAt (tailZ β p P L N) 5=(-a^2/96) • tangent (H₀ Y₀ Y₀) M₀ l +
      (a^2/20) • H₀ Y₀ (tangent Y₀ M₀ l) := by
  rw [pg.tail5 g e,pg.force_flat e]
  simp only [map_smul,map_add,g.grav,tangent]
  module

lemma flat_sixth (g : Balanced m j₂ j₃ l) (e : β=0) (h : a≠0) :
    wave X₀ Y₀ M₀ H₀ l=0 := by
  have d:=(pg.principal g).2.2 e
  rw [pg.tail_flat g e,pg.tail4 g,pg.force_flat e,pg.fork g] at d
  have tC (U : Vec ℝ) : bracket X₀ T₀ U = bracket X₀ Y₀ U := by
    rw [bracket_add₂,bracket_scale₂,bracket_same,mul_zero,zero_add]
  rw [tC,show M₀ T₀+l • T₀=tangent Y₀ M₀ l by rw [tangent_translate g.grav];rfl] at d
  simp only [e,mul_zero,zero_mul,zero_div,zero_smul,g.grav,add_zero,bracket_add₃,
    bracket_scale₂,bracket_scale₃,swapped] at d
  apply (mul_right_injective₀ (pow_ne_zero 2 h))
  dsimp only
  unfold wave
  linear_combination d

lemma sixth (g : Balanced m j₂ j₃ l) (e : β=0) (h : a≠0) :
    obstruction X₀ T₀ M₀ H₀ l=0 := by
  have b := pg.fifth g h
  have u := pg.flat_sixth g e h
  rw [wave_translate g.grav rfl (show T₀ 0=0 from rfl)] at u
  rw [e] at b
  unfold obstruction
  linear_combination u - ratio M₀ l * b

end Ledger

end LineGuard
