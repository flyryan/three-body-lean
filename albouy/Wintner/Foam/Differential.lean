module

public import Foam.Badge

@[expose] public section
noncomputable section
namespace Foam
open Set Filter Topology Polynomial

local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
open Horizon
variable {i j : Profile} {a b f g w : ps}
local notation "χ" => (algebraMap ℝ ℂ)

def grad (i : Profile) : ps := pc i.1+pc i.2*px

lemma poly_d (g : Profile) : δ (poly g)=2*grad g := by
  simp only [poly,grad,map_add,PowerSeries.derivative_one,Derivation.leibniz,
    smul_eq_mul,PowerSeries.derivative_C,PowerSeries.derivative_X,PowerSeries.derivative_X_sq]
  have t : δ 2=0 := by
    rw [←one_add_one_eq_two,map_add,PowerSeries.derivative_one,add_zero]
  rw [t,_root_.map_ofNat]
  ring

lemma denom_d (b : BranchOK j) : δ (denom j)=grad j*invr j := by
  have w := congrArg δ b.square
  rw [pow_two,Derivation.leibniz,smul_eq_mul,poly_d] at w
  apply mul_left_cancel₀ (show 2≠(0:ps) by
    intro r;have v := congrArg PowerSeries.constantCoeff r;rw [_root_.map_ofNat] at v;norm_num at v)
  linear_combination invr j*w - 2*δ (denom j)*b.inverse

lemma pull_three (b : BranchOK j) : poly j * invr j ^ 3 = invr j := by
  rw [←b.square,pow_succ (invr j) 2,←mul_assoc,←mul_pow,b.inverse]
  simp

lemma invr_d (b : BranchOK j) : δ (invr j)= -(grad j*invr j^3) := by
  have w := congrArg δ b.inverse
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,denom_d b,PowerSeries.derivative_one] at w
  linear_combination invr j*w - δ (invr j)*b.inverse

lemma radial_eq (b : BranchOK j) (h : j.2=j.1^2) : denom j=1+pc j.1*px := by
  have w := b.square
  rw [poly,h,_root_.map_pow] at w
  have e : denom j ^2=(1+pc j.1*px)^2 := by rw [w];ring
  apply (sq_eq_sq_iff_eq_or_eq_neg.mp e).resolve_right
  intro n
  have z := b.initial
  rw [n,_root_.map_neg,_root_.map_add,_root_.map_one,_root_.map_mul,
    PowerSeries.constantCoeff_X] at z
  norm_num at z

lemma radial_quotient (b : BranchOK j) (h : j.2=j.1^2) : QuotientGerm (invr j) := by
  apply ((qone.add ((qC j.1).mul qX))).pull
  · rw [←radial_eq b h];exact nz b
  rw [←radial_eq b h,b.inverse];exact qone

end Foam
