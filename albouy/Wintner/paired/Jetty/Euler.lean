module

public import Brine.Driven
public import Mathlib.RingTheory.PowerSeries.Derivative

@[expose] public section
noncomputable section
namespace Jetty
open Set Filter Topology Horizon Brine
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "coef" => (PowerSeries.coeff (R:=ℝ))
variable {f g h k : ℝ→ℝ} {A B C E F K H : ps} {x a b c : ℝ}
def δ (x : ps) : ps := -px*(PowerSeries.derivative x)

lemma δ_coeff (A : ps) (n:ℕ) : coef n (δ A)= -(n:ℝ)*coef n A := by
  cases n with
  | zero => simp [δ]
  | succ k =>
    rw [δ,neg_mul,map_neg,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_derivative]
    push_cast
    ring

lemma δ_add (A B : ps) : δ (A+B)=δ A+δ B := by rw [δ,map_add,mul_add];rfl
lemma δ_sub (A B : ps) : δ (A-B)=δ A-δ B := by rw [δ,map_sub,mul_sub];rfl

lemma δ_mul (A B : ps) : δ (A*B)=δ A*B+A*δ B := by
  simp only [δ,Derivation.leibniz,smul_eq_mul]
  ring

lemma δ_fixed (a : ℝ) : δ (pc a)=0 := by simp [δ]
lemma δ_one : δ 1=0 := by rw [δ,PowerSeries.derivative_one,mul_zero]
lemma δ_X : δ px= -px := by simp [δ]

lemma δ_pow (A : ps) (n : ℕ) : δ (A^(n+1))=(n+1:ps)*A^n*δ A := by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [pow_succ _ (n+1),δ_mul,ih,Nat.cast_succ,pow_succ A]
    ring

end Jetty
