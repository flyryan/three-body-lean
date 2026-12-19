module

public import Shuttle.Vary

@[expose] public section
noncomputable section
namespace Shuttle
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
variable {L : Grid ι} {k a : ℝ} {h : Profile} {W : Row ι ℝ} {Z : ι→ℝ}

open Wake
variable {P : ι→ι→ℝ} {T : ι→ℝ}

open Loom
variable {q' v' : ℝ → Row ι ℝ} {b' : Row ι ℝ}

lemma couple_add (x y : V ps) : couple x y=couple x 0+couple 0 y := by
  funext i
  apply TrivSqZeroExt.ext <;> simp only [couple,Pi.add_apply,fst_add,snd_add,primal,tangent_part,Pi.zero_apply,add_zero,zero_add]

lemma part_sheet (P H : ι→ι→ps) (X Y : ι→ps) :
    sheet (board P H) (duoCol X Y)=
    sheet (board P H) (duoCol X 0)+duoCol 0 (sheet P Y) := by
  funext i
  apply TrivSqZeroExt.ext
  · simp only [duoCol,sheet,board,primal,fst_add,fst_sub,fst_sum,
      fst_mul,Pi.zero_apply,add_zero,Pi.add_apply]
  simp only [duoCol,sheet,board,primal,tangent_part,Pi.add_apply,snd_add,fst_sub,snd_sub,
    snd_sum,DualNumber.snd_mul,Pi.zero_apply,sub_self,mul_zero,zero_add,
    sum_add_distrib]
  exact add_comm _ _

omit [Fintype ι] in
lemma half (σ : Label→ι) (X : ι→ps) :
    cut σ (duoCol 0 X)=couple 0 (cut σ X) := by rw [clip,clip_zero]

end Shuttle
