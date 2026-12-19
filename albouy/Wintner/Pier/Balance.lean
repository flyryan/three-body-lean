module

public import Pier.Tick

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

lemma combine {n : ℕ} (b : D n (D (n+1) B)=ray k*F)
    (h : D (n+1) (D (n+2) U)=F) :
    D n (D (n+1) (D (n+2) (B-ray k*U)))=2*F := by
  rw [sub,sub,sub,commute (n+1) (n+2) B,commute n (n+2) (D (n+1) B),b,
    slope,slope,sub,sub,translate,translate]
  rw [h,commute (n+2) (n+3) U,commute (n+1) (n+3),h]
  simp only [D,Nat.cast_add,Nat.cast_ofNat]
  ring

lemma identity (b : D 1 (D 2 B)=ray k*G)
    (h : D 2 (D 3 U)=G) (r : D 2 (D 3 R)=ray k*H)
    (j : D 3 (D 4 V)=H)
    (e : ray a*(R-ray k*V)=B-ray k*U) :
    D 4 G=D 1 H-px*pc a*D 5 H := by
  have c := combine b h
  have d := combine r j
  change D 2 (D 3 (D 4 (R-ray k*V)))=2*H at d
  rw [←e] at c
  have i := congrArg (D 4) c
  change D 4 (D 1 (D 2 (D 3 (ray a*(R-ray k*V)))))=_ at i
  rw [commute 4 1,commute 4 2,commute 4 3,slope,sub,translate,sub,translate,sub,
    translate] at i
  norm_num only [Nat.reduceAdd] at i
  rw [d,commute 4 5,commute 3 5,commute 2 5,d] at i
  have t : tick 2=0 := by
    rw [tick,←one_add_one_eq_two,map_add,PowerSeries.derivative_one,zero_add,mul_zero]
  rw [only 1 _ _ t,only 5 _ _ t,only 4 _ _ t] at i
  apply mul_left_cancel₀ (show (2:ps)≠0 by
    rw [←map_ofNat (PowerSeries.C (R:=ℝ))]
    exact (map_ne_zero_iff _ PowerSeries.C_injective).mpr (by norm_num))
  linear_combination -i

end Pier
