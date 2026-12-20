module

public import LineGuard.EdgesDrive

@[expose] public section
noncomputable section
namespace LineGuard
open Set Filter Topology Polynomial Horizon
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {f g h q v : ℝ → ℝ} {u w a c d b : ℝ} {n i k : ℕ} {s p r : ps}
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

theorem p0 : rowAt P 0=X₀ := funext pg.first.start
theorem p1 : rowAt P 1=β • T₀ := funext pg.first.offset
theorem l0 : rowAt L 0=0 := funext pg.second.start
theorem l1 : rowAt L 1=p • X₀ + T₀ := funext pg.second.offset
theorem n0 : rowAt N 0=0 := funext pg.third.start
theorem n1 : rowAt N 1=X₀ := funext pg.third.offset

theorem length_one (i j : Label) :
    cf 1 (metric w P L N i j) = 2*β*gap X₀ i j*gap T₀ i j := by
  simp only [metric,map_add,PowerSeries.coeff_C_mul]
  norm_num [pow_two,map_sub,Strait.convolve,
    Finset.sum_range_succ,pg.first.start,pg.first.offset,pg.second.start,pg.third.start,gap]
  ring

theorem length_two (i j : Label) :
    cf 2 (metric w P L N i j) = 2*gap X₀ i j*gap (rowAt P 2) i j + β^2*(gap T₀ i j)^2 +
      (p*gap X₀ i j+gap T₀ i j)^2 + w*(gap X₀ i j)^2 := by
  simp only [metric,map_add,PowerSeries.coeff_C_mul]
  norm_num [pow_two,map_sub,Strait.convolve,Finset.sum_range_succ,
    pg.first.start,pg.first.offset,pg.second.start,pg.second.offset,pg.third.start,pg.third.offset,gap,rowAt]
  ring

theorem length_three (hn : rowAt N 2=0) (e : β=0) (i j : Label) :
    cf 3 (metric w P L N i j) = 2*gap X₀ i j*gap (rowAt P 3) i j +
      2*gap (p • X₀ + T₀) i j*gap (rowAt L 2) i j := by
  have z (i : Label) : cf 2 (N i)=0 := congrFun hn i
  simp only [metric,map_add,PowerSeries.coeff_C_mul]
  norm_num [pow_two,map_sub,Strait.convolve,Finset.sum_range_succ,
    pg.first.start,pg.first.offset,pg.second.start,pg.second.offset,pg.third.start,pg.third.offset,
    gap,rowAt,e,z]
  ring

end Ledger

end LineGuard
