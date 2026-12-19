module

public import Pier.Terms

@[expose] public section
noncomputable section
namespace Pier
open Set Filter Topology Polynomial

local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
open Horizon Foam
open scoped Classical
variable {g : Profile} {a k : ℝ} {F G H R B U V : ps}

def axe (a : ℝ) : ℝ[X] := 1-X*C a
def pin (g : Profile) : ℝ[X] := X*(C g.1+C g.2*X)
def line (a : ℝ) (g : Profile) : ℝ[X] :=
  (C 4-C 5*X*C a)*curve g - C 5 * axe a * pin g
def quad (a l : ℝ) (g : Profile) : ℝ[X] :=
  ((1-C 5*X*C a)*curve g - C 5 * axe a * pin g -
    C 5*C l*axe a*axe a*(1-C 7*X*C a))*curve g +
    C 35*C l*axe a*axe a*axe a * pin g
def mark (a p l b : ℝ) (g : Profile) : ℝ[X] :=
  C p * line a g * curve g - C b * quad a l g

lemma ninth (d : BranchOK g) :
    poly g * invr g^9=invr g^7 := by
  rw [←d.square,show (9:ℕ)=2+7 by decide,pow_add,←mul_assoc,←mul_pow,d.inverse]
  simp

lemma mark_ps (d : BranchOK g) (a p l b : ℝ) :
    (mark a p l b g : ps)*invr g^9 =
    D 4 (first a p g)-(D 1 (second a l b g)-px*pc a*D 5 (second a l b g)) := by
  rw [core₁ d,core₂ d]
  simp only [mark,line,quad,axe,pin,coe_sub,coe_add,coe_mul,coe_C,coe_X,coe_one,
    curve_series,ray,grad]
  simp only [_root_.map_ofNat]
  simp only [mul_assoc,sub_mul,add_mul]
  simp only [ninth d,seventh d]
  ring

end Pier
