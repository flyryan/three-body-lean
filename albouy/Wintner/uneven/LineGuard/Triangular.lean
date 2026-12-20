module

public import LineGuard.Extract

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

def arm (p : ℝ) (L N : Label→ps) := L-pc p • N

def front (β p : ℝ) (P L N : Label→ps) := P-pc β • arm p L N

def tailZ (β p : ℝ) (P L N : Label→ps) := N-px • front β p P L N

lemma arm_coeff (n : ℕ) : rowAt (arm p L N) n = rowAt L n-p • rowAt N n := by
  funext i
  simp only [arm,rowAt,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,PowerSeries.coeff_C_mul]

lemma front_coeff (n : ℕ) :
    rowAt (front β p P L N) n = rowAt P n-β • rowAt (arm p L N) n := by
  funext i
  simp only [front,rowAt,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,PowerSeries.coeff_C_mul]

lemma tail_coeff (n : ℕ) :
    rowAt (tailZ β p P L N) (n+1) = rowAt N (n+1)-rowAt (front β p P L N) n := by
  funext i
  simp only [tailZ,rowAt,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,
    PowerSeries.coeff_succ_X_mul]

lemma Ledger.still (e : Ledger m j₂ j₃ l a β δ t p w J P L N) (k : ℕ) :
    volAt (rowAt (front β p P L N)) (rowAt (arm p L N))
      (rowAt (tailZ β p P L N)) k = 0 := by
  rw [← bracket_coeff]
  unfold tailZ front arm
  rw [shear,bracket,e.flat,map_zero]

theorem low_volume {U V W : ℕ→Label→ℝ}
    (z₁ : U 1=0) (z₂ : V 0=0)
    (z₃ : W 0=0) (z₄ : W 1=0) (z₅ : W 2=0)
    (h : ∀ n, volAt U V W n=0) :
    bracket (U 0) (V 1) (W 3)=0 ∧
    bracket (U 0) (V 1) (W 4)+bracket (U 0) (V 2) (W 3)=0 ∧
    (W 3=0 → bracket (U 0) (V 1) (W 5)+bracket (U 0) (V 2) (W 4)=0) := by
  refine ⟨?_,?_,fun z₆=>?_⟩
  · simpa [volAt,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
      z₁,z₂,z₃,z₄,z₅,bracket_zero₁,bracket_zero₂,bracket_zero₃] using h 4
  · simpa [volAt,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
      z₁,z₂,z₃,z₄,z₅,bracket_zero₁,bracket_zero₂,bracket_zero₃] using h 5
  · simpa [volAt,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
      z₁,z₂,z₃,z₄,z₅,z₆,bracket_zero₁,bracket_zero₂,bracket_zero₃] using h 6

end LineGuard
