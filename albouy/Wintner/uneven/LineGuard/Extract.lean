module

public import LineGuard.Volume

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

def rowAt (P : Label→ps) (n : ℕ) (i : Label) := cf n (P i)

def volAt {R : Type} [CommRing R] (P L N : ℕ→Label→R) (k : ℕ) : R :=
  ∑ ij ∈ Finset.antidiagonal k, ∑ rs ∈ Finset.antidiagonal ij.2,
    bracket (P ij.1) (L rs.1) (N rs.2)

lemma bracket_coeff (P L N : Label→ps) (k : ℕ) :
    cf k (bracket P L N) = volAt (rowAt P) (rowAt L) (rowAt N) k := by
  simp only [volAt,bracket_eq,rowAt,map_add,map_sub,PowerSeries.coeff_mul,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum,mul_sub]

lemma Ledger.vanishes (d : Ledger m j₂ j₃ l a β δ t p w J P L N) (k : ℕ) :
    volAt (rowAt P) (rowAt L) (rowAt N) k = 0 := by
  rw [← bracket_coeff,bracket,d.flat,map_zero]

lemma atZero (h : ∀ i, cf k (P i)=0) : rowAt P k=0 :=
  funext h

end LineGuard
