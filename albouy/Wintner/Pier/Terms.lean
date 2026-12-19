module

public import Pier.Balance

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

def first (a p : ℝ) (g : Profile) : ps := pc p * (ray a * invr g^5)

def second (a l b : ℝ) (g : Profile) : ps :=
  pc b * (invr g^5 - 5*pc l * ((ray a)^2*invr g^7))

lemma core₁ (d : BranchOK g) (a p : ℝ) :
    D 4 (first a p g)= pc p *
      ((4-5*px*pc a)*invr g^5-5*ray a*(px*grad g)*invr g^7) := by
  rw [first,only _ _ _ (by simp [tick])]
  simp only [D,tick,ray,map_sub,PowerSeries.derivative_one,Derivation.leibniz_pow,
    Derivation.leibniz,PowerSeries.derivative_X,PowerSeries.derivative_C,invr_d d,
    nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat]
  ring

lemma core₂ (d : BranchOK g) (a l b : ℝ) :
    D 1 (second a l b g)-px*pc a*D 5 (second a l b g)= pc b *
      ((1-5*px*pc a)*invr g^5-5*ray a*(px*grad g)*invr g^7 -
       5*pc l * (ray a)^2 * (1-7*px*pc a)*invr g^7 +
       35*pc l * (ray a)^3 * (px*grad g) * invr g^9) := by
  rw [second,only _ _ _ (by simp [tick]),only 5 _ _ (by simp [tick])]
  have v : δ 5=0 := by
    rw [←_root_.map_ofNat (PowerSeries.C (R:=ℝ)),PowerSeries.derivative_C]
  simp only [D,tick,ray,map_sub,PowerSeries.derivative_one,Derivation.leibniz_pow,
    Derivation.leibniz,PowerSeries.derivative_X,PowerSeries.derivative_C,invr_d d,v,
    nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat,Nat.cast_one]
  ring

end Pier
