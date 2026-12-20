module

public import EqualStep.Profile

@[expose] public section
noncomputable section
namespace EqualStep
open Set Filter Topology Polynomial Horizon
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {f g h q v : ℝ → ℝ} {u w a c d b : ℝ} {n i k : ℕ} {s p r : ps}
variable {ν t : ℝ}

open Tilt Four Strait Beam
variable {m : Label→ℝ} {o i j : Label} {x y z : V ℝ}
  {q v : ℝ→Row Label ℝ} {u b : Row Label ℝ} {I : Set ℝ}
  {α β γ σ ρ δ c r t p : ℝ}

variable {s A ℓ a : ℝ} {P L N : Label→ps} {J : Label→Label→ps}


def date (ν σ α β c p : ℝ) := -(2*ν+α)-β*c*p/σ

variable (fr : Tilted u b x y z σ α β γ) (e : Offset (axis b 0 y) c p δ t)
include fr e

lemma Tilted.across (ν : ℝ) :
    (fun i => σ⁻¹ * (σ/c * shiftTerm ν (date ν σ α β c p) u b 0 x i)) =
      (fun i => β*shape δ t i) := by
  funext i
  dsimp only [shiftTerm,date]
  rw [fr.fore,e.eqn,fr.coord]
  field_simp [fr.ne,e.nz]
  ring

lemma Tilted.sideways (ν : ℝ) (a : ℝ) :
    (fun i => σ⁻¹ * (σ/c * shiftTerm ν a u b 0 y i)) =
      (fun i => p*idx i+shape δ t i) := by
  funext i
  dsimp only [shiftTerm]
  rw [(fr.initial i).1,e.eqn]
  field_simp [fr.ne,e.nz]
  ring

lemma Tilted.above (ν : ℝ) (a : ℝ) :
    (fun i => σ⁻¹ / (σ/c*γ) * (σ/c * shiftTerm ν a u b 0 z i))=idx := by
  funext i
  dsimp only [shiftTerm]
  rw [(fr.initial i).2,fr.along,Pi.smul_apply,smul_eq_mul,fr.coord]
  field_simp [fr.ne,e.nz,fr.positive.ne']
  ring

omit e in
lemma Tilted.axis_eq :
    (fun i => σ⁻¹ * axis u 0 x i)=idx := by
  funext i
  rw [fr.coord,inv_mul_cancel_left₀ fr.ne]

end EqualStep
