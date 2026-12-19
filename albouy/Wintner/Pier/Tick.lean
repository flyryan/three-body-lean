module

public import Shuttle.Remainder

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

def D (n : ℕ) (F : ps) : ps := n*F+tick F

def ray (a : ℝ) : ps := 1-px*pc a

lemma D_coeff (n i : ℕ) (F : ps) :
    PowerSeries.coeff i (D n F)=(n+(i:ℝ))*PowerSeries.coeff i F := by
  rw [D,map_add,PowerSeries.coeff_natCast_mul,tick_coeff,add_mul]

lemma commute (i j : ℕ) (F : ps) : D i (D j F)=D j (D i F) := by
  ext n
  rw [D_coeff,D_coeff,D_coeff,D_coeff,mul_left_comm]

lemma sub (n : ℕ) (F G : ps) : D n (F-G)=D n F-D n G := by
  ext i
  rw [D_coeff,map_sub,map_sub,D_coeff,D_coeff,mul_sub]

lemma add (n : ℕ) (F G : ps) : D n (F+G)=D n F+D n G := by
  ext i
  simp only [D_coeff,map_add,mul_add]

lemma only (n : ℕ) (f F : ps) (t : tick f=0) : D n (f*F)=f*D n F := by
  rw [D,D,tick_mul,t]
  ring

lemma translate (a : ℝ) (i : ℕ) (F : ps) :
    D i (px*pc a*F)=px*pc a*D (i+1) F := by
  rw [D,D,Nat.cast_add,Nat.cast_one,tick_mul,tick_mul]
  simp only [tick,PowerSeries.derivative_X,PowerSeries.derivative_C]
  ring

lemma slope (a : ℝ) (i : ℕ) (F : ps) :
    D i (ray a*F)=D i F-px*pc a*D (i+1) F := by
  rw [ray,sub_mul,one_mul,sub,translate]

end Pier
