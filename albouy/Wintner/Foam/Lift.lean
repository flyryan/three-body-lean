module

public import Foam.Differential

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

variable {r s a b : ℝ}

/-- Integrating an edge force only requires an affine numerator
times the inverse square root. -/
def line (a b : ℝ) : ps := pc a+pc b*px

lemma line_q (a b : ℝ) : QuotientGerm (line a b) := (qC a).add ((qC b).mul qX)

lemma line_d (a b : ℝ) : δ (line a b)=pc b := by
  simp only [line,_root_.map_add,Derivation.leibniz,smul_eq_mul,
    PowerSeries.derivative_C,PowerSeries.derivative_X,mul_one,mul_zero,add_zero,zero_add]

lemma lift_d (v : BranchOK j) (a b : ℝ) :
    δ (line a b*invr j)=line (b-j.1*a) (j.1*b-j.2*a)*invr j^3 := by
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,line_d,invr_d v]
  have h := pull_three v
  simp only [line,grad,_root_.map_sub,_root_.map_mul]
  rw [poly] at h
  linear_combination -pc b*h

/-- The radial numerator condition encodes collinearity of an edge
and its acceleration difference when the quadratic is a square. -/
lemma lift_coeff (j : Profile) (r s : ℝ) (h : j.2=j.1^2 → s=j.1*r) :
    ∃ a b, b-j.1*a=r ∧ j.1*b-j.2*a=s := by
  by_cases n : j.2=j.1^2
  · exact ⟨0,r,by ring,by rw [h n,mul_zero,sub_zero]⟩
  let u := (j.1*r-s)/(j.2-j.1^2)
  refine ⟨u,r+j.1*u,by ring,?_⟩
  have x : u*(j.2-j.1^2)=j.1*r-s := div_mul_cancel₀ _ (sub_ne_zero.mpr n)
  linear_combination -x

def piece (j : Profile) (a b : ℝ) := line a b*invr j-pc a

lemma reciprocal_one (v : BranchOK j) : PowerSeries.constantCoeff (invr j)=1 := by
  have x := congrArg PowerSeries.constantCoeff v.inverse
  rwa [_root_.map_mul,v.initial,one_mul,_root_.map_one] at x

lemma piece_start (v : BranchOK j) : PowerSeries.constantCoeff (piece j a b)=0 := by
  simp only [piece,line,_root_.map_sub,_root_.map_mul,_root_.map_add,
    PowerSeries.constantCoeff_X,PowerSeries.constantCoeff_C,reciprocal_one v,
    mul_zero,add_zero,mul_one,sub_self]

lemma piece_d (v : BranchOK j) (a b : ℝ) :
    δ (piece j a b)=line (b-j.1*a) (j.1*b-j.2*a)*invr j^3 := by
  rw [piece,_root_.map_sub,PowerSeries.derivative_C,sub_zero,lift_d v]

end Foam
