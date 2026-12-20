module

public import Moor.Drive

@[expose] public section
noncomputable section
namespace Moor
open Set Filter Topology Brine Horizon Jetty
open scoped Classical Matrix ContDiff
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cc" => (PowerSeries.constantCoeff (R:=ℝ))
local notation "dc" => (PowerSeries.coeff (R:=ℝ) 1)
local notation "coef" => (PowerSeries.coeff (R:=ℝ))
variable {A B C₀ E F P Q T H : ps} {a b j c h t : ℝ}
variable {f g l z : ℝ→ℝ} {p q : Deck} {i n k m : ℕ}
open Polynomial
def carry (f:ℝ→ℝ) (n:ℕ) : ps :=
  if n<3 then 0 else PowerSeries.derivative (row f (n-3))

lemma carry_coef (a:All f) (n k:ℕ) : coef k (carry f n)=(derivative (seq f (n+3*k))).coeff k:=by
  rw [carry,coeff_derivative]
  split_ifs with h
  · have v:=repr_bound a (n+3*k)
    rw [map_zero,coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]
  rw [PowerSeries.coeff_derivative,row,PowerSeries.coeff_mk,show n-3+3*(k+1)=n+3*k by omega]

lemma motion (a:All f) (b:All g) (w:Jetty.Flow f g) (n:ℕ):
    row g n = δ (row f n) - pc (n/3:ℝ)*row f n + pc (1/3)*carry f n:=by
  ext k
  have e:=congrArg (fun p:ℝ[X]=>p.coeff k) (seq_drive a b w (n+3*k))
  have r : (3:ℝ[X])=Polynomial.C 3:=by simp [map_ofNat]
  simp only [r,coeff_sub,Polynomial.coeff_C_mul] at e
  rw [map_add,map_sub,δ_coeff,PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul,carry_coef a]
  simp only [row,PowerSeries.coeff_mk]
  push_cast at e
  linarith

lemma low (a:All f) (b:All g) (w:Jetty.Flow f g) (h:n<3):
    row g n = δ (row f n) - pc (n/3:ℝ)*row f n:=by
  rw [motion a b w,carry,ite_eq_left h,mul_zero,add_zero]

end Moor
