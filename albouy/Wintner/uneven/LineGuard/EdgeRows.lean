module

public import LineGuard.Lengths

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

lemma edge_first (e : i≠j) :
    coeffEdge J 1 i j = -3*β*tilt X₀ T₀ i j := by
  have hn := pg.separated e
  rw [pg.drive e 0]
  norm_num [Finset.sum_range_succ,Strait.weight,pg.length_one,pg.base,tilt]
  unfold gap at *
  field_simp

lemma edge_second (e : i≠j) :
    coeffEdge J 2 i j =
    -3*tilt X₀ (rowAt P 2) i j + (6*β^2-3/2)*warp X₀ T₀ i j +
    (-3*p)*tilt X₀ T₀ i j + (-3/2*(p^2+w))*baseEdges X₀ i j := by
  have hn := pg.separated e
  rw [pg.drive e 1]
  norm_num [Finset.sum_range_succ,Strait.weight,pg.length_one,pg.length_two,
    pg.edge_first e,pg.base,tilt,warp]
  unfold gap at *
  field_simp
  ring

lemma edge_third (e : i≠j) (hn : rowAt N 2=0) (hβ : β=0) :
    coeffEdge J 3 i j*gap X₀ i j =
    -3*baseEdges X₀ i j*gap (rowAt P 3) i j +
    -3*tilt X₀ (p • X₀ + T₀) i j*gap (rowAt L 2) i j := by
  have hd := pg.separated e
  rw [pg.drive e 2]
  norm_num [Finset.sum_range_succ,Strait.weight,pg.length_one,pg.length_three hn hβ,
    pg.edge_first e,pg.base,tilt,hβ]
  unfold gap at *
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

end Ledger

end LineGuard
