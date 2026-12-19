module

public import Tide.SignalRoot

@[expose] public section
noncomputable section
namespace Tide
open Set Filter Topology Polynomial
open Foam Horizon Reef
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
local notation "bk" => PowerSeries (PowerSeries ℝ)
local notation "bc" => (PowerSeries.C (R:=ps))
local notation "bx" => (PowerSeries.X (R:=ps))
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
local notation "atₑ" => (PowerSeries.coeff (R:=ps))

local notation "cz" => PowerSeries ℂ
local notation "zc" => (PowerSeries.C (R:=ℂ))
local notation "zx" => (PowerSeries.X (R:=ℂ))
local notation "atₓ" => (PowerSeries.coeff (R:=ℂ))
variable {b A B : ℂ} {p q : ℤ} {c : ℝ} {z f g : ps} {R : Graph}
variable {F H U : bk} {F' H' : cz} {n : ℕ}
local notation "der" => (PowerSeries.derivative (R:=ps))
local notation "derZ" => (PowerSeries.derivative (R:=ℂ))
def number : ℕ→ℂ
| 0 => 1
| n+1 => number n * (-(2*n+5)/(2*(n+1)))

lemma nonzero (n : ℕ) : number n≠0 := by
  induction n with
  | zero => simp [number]
  | succ n h =>
    have a : (2:ℂ)*n+5≠0 := by exact_mod_cast (show 2*n+5≠0 by omega)
    have b : (n:ℂ)+1≠0 := by exact_mod_cast (show n+1≠0 by omega)
    rw [number]
    exact mul_ne_zero h (div_ne_zero (neg_ne_zero.mpr a) (mul_ne_zero (by norm_num) b))

def line (A B : ℂ) : cz := zc A + zc B * zx

lemma line_zero : atₓ 0 (line A B)=A := by simp [line]

lemma line_rate (F' : cz) (n : ℕ) : atₓ n (line A B * derZ F') =
    A *(atₓ (n+1) F'*(n+1)) + B*(atₓ n F'*n) := by
  rw [line,add_mul,mul_assoc,map_add,PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul,
    PowerSeries.coeff_derivative]
  cases n with
  | zero => simp
  | succ n => rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_derivative,Nat.cast_succ]

lemma rate_power (e : line A B * F'^2=1) :
    2*(line A B*derZ (F'^5)) = -5*(zc B*F'^5) := by
  have v := link e
  rw [show derZ (line A B)=zc B by
    rw [line,map_add,PowerSeries.derivative_C,PowerSeries.derivative_C_mul_X,zero_add]] at v
  rw [PowerSeries.derivative_pow]
  norm_num
  linear_combination 5*F'^4*v

lemma coefficient (e : line A B * F'^2=1) (n : ℕ) :
    A * (2*(n+1)) * atₓ (n+1) (F'^5) =
      -(2*n+5)*B*atₓ n (F'^5) := by
  have v:=congrArg (atₓ n) (rate_power e)
  rw [neg_mul,map_neg,PowerSeries.coeff_ofNat_mul,PowerSeries.coeff_ofNat_mul,
    PowerSeries.coeff_C_mul,line_rate] at v
  linear_combination v

theorem weights (e : line A B * F'^2=1) (n : ℕ) :
    atₓ n (F'^5) = number n*(atₓ 0 F')^5*(B/A)^n := by
  have z := top_zero e
  rw [line_zero] at z
  have a : A≠0 := fun p=>by simp [p] at z
  induction n with
  | zero => simp [number,PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n h =>
    have b : (n:ℂ)+1≠0 := by exact_mod_cast (show n+1≠0 by omega)
    apply mul_left_cancel₀ (show A * (2*(n+1)) ≠ 0 from
      mul_ne_zero a (mul_ne_zero (by norm_num) b))
    rw [coefficient e,h,number,pow_succ (B/A)]
    field_simp

end Tide
