module

public import LineGuard.Signals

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

lemma fourth (g : Balanced m j₂ j₃ l) (h : a≠0) : β*B₀=0 := by
  have d:=(pg.principal g).1
  rw [pg.tail3 g,bracket_scale₃,mul_assoc] at d
  exact (mul_eq_zero.mp d).resolve_left h

set_option maxHeartbeats 850000 in
lemma fifth (g : Balanced m j₂ j₃ l) (h : a≠0) :
    (1-4*β^2)*J₀+p*B₀/4=0 := by
  have d:=(pg.principal g).2.1
  rw [pg.tail4 g,pg.force_two,pg.p2,pg.fork g,pg.tail3 g] at d
  simp only [map_add,map_smul,g.grav,bracket_add₂,bracket_add₃,bracket_scale₂,
    bracket_scale₃,swapped,swapped',twice (Y:=T₀) g.grav rfl rfl] at d
  have f:=pg.fourth g h
  apply (mul_right_injective₀ h)
  dsimp only
  rw [mul_zero]
  simp only [knot,bend] at f ⊢
  linear_combination d - a^2*(17*l-(tr M₀+l))/24*f

end Ledger

end LineGuard
