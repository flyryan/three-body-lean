module

public import LineGuard.Grid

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

variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 67]
variable {T X Y Z : Vec ℝ} {T' X' Y' Z' : Vec F}

set_option maxHeartbeats 4000000
lemma val_bend0 : bend grid ![0,0,1,0] opM=35 := by decide +kernel
lemma val_bend1 : bend grid ![0,0,1,1] opM=57 := by decide +kernel
lemma val_bend2 : bend grid ![0,0,0,1] opM=11 := by decide +kernel

lemma val_knot0 : knot grid ![0,0,1,0] opH=60 := by decide +kernel
lemma val_knot1 : knot grid ![0,0,1,1] opH=16 := by decide +kernel
lemma val_knot2 : knot grid ![0,0,1,-1] opH=3 := by decide +kernel
lemma val_knot3 : knot grid ![0,0,0,1] opH=32 := by decide +kernel

lemma val_ob0 : obstruction grid ![0,0,1,0] opM opH 8=56 := by decide +kernel
lemma val_ob1 : obstruction grid ![0,0,1,1] opM opH 8=5 := by decide +kernel
lemma val_ob2 : obstruction grid ![0,0,1,-1] opM opH 8=61 := by decide +kernel
lemma val_ob3 : obstruction grid ![0,0,0,1] opM opH 8=64 := by decide +kernel

end LineGuard
