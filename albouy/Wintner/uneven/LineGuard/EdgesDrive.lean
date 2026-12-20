module

public import LineGuard.Impulse
public import LineGuard.Hessian
public import Strait.Drive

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

abbrev gap {R : Type} [Sub R] (X : Vec R) (i j : Label) := X j - X i

lemma Ledger.separated (h : Ledger m j₂ j₃ l a β δ t p w J P L N)
    (e : i≠j) : gap (sites j₂ j₃) i j ≠ 0 := by
  have k := h.law _ _ e
  intro he
  have hd : cf 0 (J i j)=0 := by
    rw [h.start]
    simpa [gap] using he
  have hh:=congrArg (PowerSeries.constantCoeff (R:=ℝ)) k
  rw [map_mul,map_pow,map_one,←PowerSeries.coeff_zero_eq_constantCoeff_apply,hd] at hh
  norm_num at hh

lemma Ledger.metric_start (h : Ledger m j₂ j₃ l a β δ t p w J P L N) (i j : Label) :
    cf 0 (metric w P L N i j)=(gap (sites j₂ j₃) i j)^2 := by
  have e (x y : ps) : cf 0 (x*y)=cf 0 x*cf 0 y := by
    rw [Strait.convolve]
    simp
  simp only [metric,sq,map_add,e,map_sub,h.first.start,h.second.start,h.third.start,
    sub_zero,mul_zero,add_zero,gap]

lemma gap_drive {q₀ : ps} {d : ℝ} (h : q₀^2 * s^3=1) (e : d≠0) (hs : cf 0 s=d^2) (n : ℕ) :
    cf (n+1) q₀ = ∑ k∈Finset.range (n+1),Strait.weight n k *
      ((cf (k+1) s/d^2) * cf (n-k) q₀) := by
  let D := pc (1/d^2)*s
  let Q := pc (|d|^3)*q₀
  have f : D^3 * Q^2 = 1 := by
    have eq : (1/d^2)^3*(|d|^3)^2=1 := by
      rw [← pow_mul, Nat.mul_comm 3 2, pow_mul, sq_abs]
      field_simp
    unfold D Q
    rw [mul_pow,mul_pow,mul_mul_mul_comm,←map_pow,←map_pow,←map_mul,eq,map_one,
      one_mul,mul_comm,h]
  have g : cf 0 D=1 := by
    unfold D
    rw [PowerSeries.coeff_C_mul,hs,one_div_mul_cancel (pow_ne_zero 2 e)]
  have k := Strait.drive f g n
  apply mul_left_cancel₀ (pow_ne_zero 3 (abs_ne_zero.mpr e))
  simp only [D,Q,PowerSeries.coeff_C_mul] at k
  rw [k,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma Ledger.drive (h : Ledger m j₂ j₃ l a β δ t p w J P L N)
    (e : i≠j) (n : ℕ) :
    coeffEdge J (n+1) i j = ∑ k∈Finset.range (n+1),Strait.weight n k *
      ((cf (k+1) (metric w P L N i j)/(gap (sites j₂ j₃) i j)^2) *
         coeffEdge J (n-k) i j) :=
  gap_drive (h.law i j e) (h.separated e) (h.metric_start i j) n

end LineGuard
