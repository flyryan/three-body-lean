module

public import LineGuard.Second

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

lemma four {X Y : Vec ℝ} (d : Table (fun i=>a*m i) 0 (a*l/2) J X Y P) :
    rowAt P 4=(a/12) •
      (act m (coeffEdge J 0) (rowAt P 3)+
        act m (coeffEdge J 1) (rowAt P 2)+
        act m (coeffEdge J 2) (rowAt P 1)+
        act m (coeffEdge J 3) (rowAt P 0)+
        (l*(1-(3-1)*3/2)) • rowAt P 3) := by
  have f:=Table_impulse (n:=3) d (by decide)
  norm_num [loading,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ] at f ⊢
  exact f


lemma five {X Y : Vec ℝ} (d : Table (fun i=>a*m i) 0 (a*l/2) J X Y P) :
    rowAt P 5=(a/20) •
      (act m (coeffEdge J 0) (rowAt P 4)+
        act m (coeffEdge J 1) (rowAt P 3)+
        act m (coeffEdge J 2) (rowAt P 2)+
        act m (coeffEdge J 3) (rowAt P 1)+
        act m (coeffEdge J 4) (rowAt P 0)+
        (l*(1-(4-1)*4/2)) • rowAt P 4) := by
  have f:=Table_impulse (n:=4) d (by decide)
  norm_num [loading,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ] at f ⊢
  exact f

end Ledger

end LineGuard
