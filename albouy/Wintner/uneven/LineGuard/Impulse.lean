module

public import LineGuard.Linear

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

def coeffEdge (J : Pairs ps) (n : ℕ) : Pairs ℝ := fun i j=>cf n (J i j)

def loading (m : Vec ℝ) (J : Pairs ps) (P : Vec ps) (n : ℕ) :=
  ∑ k ∈ Finset.antidiagonal n, act m (coeffEdge J k.1) (rowAt P k.2)

lemma load_one (m : Vec ℝ) (a : ℝ) (J : Pairs ps) (P : Vec ps) (i : Label) (n : ℕ) :
    cf n (EqualStep.pull (fun k=>a*m k) J P i) =
      a * ∑ k ∈ Finset.antidiagonal n, accel m (coeffEdge J k.1) (rowAt P k.2) i := by
  simp only [EqualStep.pull,map_sum,mul_assoc,PowerSeries.coeff_C_mul]
  simp only [PowerSeries.coeff_mul,map_sub]
  unfold accel
  rw [Finset.sum_comm (s:=Finset.antidiagonal n),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Finset.mul_sum,coeffEdge,rowAt,mul_assoc]

lemma Table_impulse {X Y : Vec ℝ}
    (d : Table (fun i=>a*m i) 0 (a*l/2) J X Y P) {n : ℕ} (hn : 0 < n) :
    rowAt P (n+1) = (a/((n+1:ℝ)*n)) •
      (loading m J P n + (l*(1-((n:ℝ)-1)*n/2)) • rowAt P n) := by
  funext i
  have h:= d.impulse i n hn
  rw [map_sub,load_one,load_one] at h
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,loading,Finset.sum_apply,act_entry,
    Finset.sum_sub_distrib,rowAt]
  have h₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [div_mul_eq_mul_div,eq_div_iff (by positivity)]
  linear_combination h

lemma Ledger.base (h : Ledger m j₂ j₃ l a β δ t p w J P L N) :
    coeffEdge J 0=baseEdges (sites j₂ j₃) := funext fun i=>funext (h.start i)

end LineGuard
