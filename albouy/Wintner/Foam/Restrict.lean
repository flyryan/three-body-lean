module

public import Foam.Law
public import Oar.Rule

@[expose] public section
noncomputable section
namespace Foam
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding grav pivot_dot lever_dot angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
open Sail
local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {g : Profile} {n : V ℝ}
open Shadow
open Ridge
variable {L : Grid ι} {k a : ℝ}

lemma varied_target (x y u h j r R w W f : V ps) (t : ps) (p q l : V dp)
    (h₀ : Horizon.weighted 0 (couple x h) (couple (t • y) j) (couple y 0)
      (couple u 0) (couple y 0) 0 p q (couple r R) l
      (couple (t • w) (t • W + f)+couple r R) (couple w W)=0) :
    4*tri u y R+tri h y w+tri x y W+tri u j w-tri u y f=0 := by
  have tri_zero₃ {α : Type} [CommRing α] (a b : V α) : tri a b 0=0 := by rw [cycle,cycle,tri_zero]
  have tri_zero₂ (a b : V ps) : tri a 0 b=0 := by rw [cycle,tri_zero]
  simp only [Horizon.weighted,diag3,tri_add₂,tri_zero₃,zero_mul,mul_zero,add_zero,zero_add] at h₀
  have e := congrArg snd h₀
  simp only [snd_add,DualNumber.snd_mul,snd_zero,couple_det,tri_zero,tri_zero₂,tri_zero₃,
    mul_zero,zero_add,zero_mul,add_zero,show fst (5:dp)=5 by exact fst_natCast 5,
    show snd (5:dp)=0 by exact snd_natCast 5,tri_add₂,tri_mul₂] at e
  rw [anti u W y,anti u f y,anti u R y] at e
  linear_combination e

lemma full_sheet (P H : ι→ι→ps) (X Y : ι→ps) :
    sheet (board P H) (duoCol X Y)=duoCol (sheet P X) (sheet H X+sheet P Y) := by
  funext i
  apply TrivSqZeroExt.ext <;>
    simp only [duoCol,sheet,board,primal,tangent_part,fst_sub,snd_sub,fst_sum,snd_sum,
      fst_mul,DualNumber.snd_mul,Pi.add_apply,Finset.sum_add_distrib,add_comm]

end Foam
