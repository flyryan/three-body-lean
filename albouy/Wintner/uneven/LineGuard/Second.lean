module

public import LineGuard.Lengths
public import Mathlib.Tactic.Module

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

local notation "Y₀" => (p • X₀ + T₀)

omit pg in
lemma two {X Y : Vec ℝ} (d : Table (fun i=>a*m i) 0 (a*l/2) J X Y P) :
    rowAt P 2=(a/2) •
      (act m (coeffEdge J 0) (rowAt P 1) + act m (coeffEdge J 1) (rowAt P 0) +
        l • rowAt P 1) := by
  have f:=Table_impulse (n:=1) d (by decide)
  norm_num [loading,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ] at f ⊢
  exact f

lemma n2 (g : Balanced m j₂ j₃ l) : rowAt N 2=0 := by
  have a₀ : act m (baseEdges X₀) X₀ = (-l) • X₀ := g.grav
  rw [two pg.third,pg.n1,pg.n0,pg.base,a₀,map_zero,add_zero,neg_smul,neg_add_cancel,smul_zero]

lemma l2 :
    rowAt L 2=(a/2) • (gravity m X₀ Y₀+l • Y₀) := by
  rw [two pg.second,pg.l1,pg.l0,pg.base,map_zero,add_zero]
  rfl

lemma fork (g : Balanced m j₂ j₃ l) :
    rowAt (arm p L N) 2=(a/2) • (gravity m X₀ T₀+l • T₀) := by
  rw [arm_coeff,pg.n2 g,pg.l2,smul_zero,sub_zero,map_add,map_smul,g.grav,
    smul_add l,smul_comm p (-l),neg_smul]
  abel_nf

omit pg in
lemma three {X Y : Vec ℝ} (d : Table (fun i=>a*m i) 0 (a*l/2) J X Y P) :
    rowAt P 3=(a/6) •
      (act m (coeffEdge J 0) (rowAt P 2)+act m (coeffEdge J 1) (rowAt P 1)+
        act m (coeffEdge J 2) (rowAt P 0)) := by
  have f:=Table_impulse (n:=2) d (by decide)
  norm_num [loading,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ] at f ⊢
  exact f

end Ledger

end LineGuard
