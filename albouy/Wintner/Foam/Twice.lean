module

public import Foam.Count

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

lemma denom_twice (v : BranchOK j) :
    δ (δ (denom j)) = pc (j.2-j.1^2) * invr j^3 := by
  rw [denom_d v,show grad j=line j.1 j.2 from rfl,lift_d v,line,
    _root_.map_sub,_root_.map_sub,_root_.map_sub,_root_.map_mul,_root_.map_mul,_root_.map_mul,_root_.map_pow]
  ring

lemma invr_radial (v : BranchOK j) (r : j.2=j.1^2) :
    δ (invr j) = -(pc j.1*(invr j)^2) := by
  have e : grad j=pc j.1*denom j := by
    rw [radial_eq v r,grad,r,_root_.map_pow];ring
  rw [invr_d v,e]
  linear_combination -pc j.1*invr j^2*v.inverse

lemma radial_twice (v : BranchOK j) (r : j.2=j.1^2) :
    δ (δ (px*px*invr j))= 2*invr j^3 := by
  have w := v.inverse
  rw [radial_eq v r] at w
  have k : δ (δ (invr j)) = 2*(pc j.1)^2*invr j^3 := by
    rw [invr_radial v r, _root_.map_neg, Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      PowerSeries.derivative_C,pow_two,Derivation.leibniz,smul_eq_mul,invr_radial v r]
    ring
  simp only [Derivation.leibniz,smul_eq_mul,_root_.map_add, PowerSeries.derivative_X,
    PowerSeries.derivative_one,k]
  rw [invr_radial v r]
  linear_combination 2*invr j*((pc j.1*px-1)*invr j-1)*w

lemma scale_twice (k : Stack f) (r : ℝ) (n : r≠0) (e : δ (δ f)=pc r*g) :
    ∃ u : ps, Stack u ∧ δ (δ u)=g := by
  refine ⟨pc r⁻¹*f,(qC _).pack.mul k,?_⟩
  simp only [Derivation.leibniz,smul_eq_mul,PowerSeries.derivative_C,mul_zero,add_zero]
  rw [e,←mul_assoc,←_root_.map_mul,inv_mul_cancel₀ n,_root_.map_one,one_mul]

lemma second_lift (v : BranchOK j) : ∃ u : ps, Stack u ∧ δ (δ u)=invr j^3 := by
  by_cases e : j.2=j.1^2
  · apply scale_twice ((qX.pack.mul qX.pack).mul (reciprocal v).pack) 2 (by norm_num)
    rw [_root_.map_ofNat,radial_twice v e]
  exact scale_twice (denominator v).pack _ (sub_ne_zero.mpr e) (denom_twice v)

end Foam
