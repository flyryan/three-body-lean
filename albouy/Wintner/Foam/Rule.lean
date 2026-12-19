module

public import Foam.Restrict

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

lemma lift_full (P H : ι→ι→ps) (Y : ι→ps) (c : Comb (angle u x) (angle u y)
    (angle (force m u) y) 0 k) (σ : Label→ι) :
    cut σ (sheet (board P H) (duoCol (shifted m u y) Y))=
      couple ((1-px*pc k) • cut σ (sheet P (col (angle u y))))
      ((1-px*pc k) • cut σ (sheet H (col (angle u y)))+cut σ (sheet P Y)) := by
  rw [full_sheet,clip,cut_sum]
  simp only [varied c,map_zero,mul_zero,sub_zero,zero_smul,zero_add,cut_scale]

namespace Visit

local notation "D" => dye m u g
variable (d : Visit m I q v u b g)
include d

lemma rule (c : Comb (angle u x) (angle u y) (angle (force m u) y) 0 k)
    (e : ∀ i j, (u i-u j) ⬝ᵥ z=0) (t : aligned u b y z)
    (σ : Label→ι) :
    4*watch σ (angle u x) (angle u y) (surge m u D) (angle u y)+
      watch σ (angle D x) (angle u y) (inferred m u) (angle u y)+
      watch σ (angle u x) (angle u y) (surgeRate m u D) (angle u y)-
      px*watch σ (angle (force m u) x) (angle u y) (surgeRate m u D) (angle u y)+
      watch σ (angle u x) (angle D y) (inferred m u) (angle u y)-
      watch σ (angle u x) (angle u y) (inferred m u) (angle D y)=0 := by
  have t₁ (P H : ι→ι→ps) :
      cut σ (sheet (board P H) (duoCol (col (angle b z)) 0)) =
      couple (cut σ (sheet P (col (angle u y)))) (cut σ (sheet H (col (angle u y)))) := by
    rw [projected,shared_sheet t,shared_sheet t]
  have t₂ : cut σ (shifted m u y)=(1-px*pc k) • constV (cut σ (angle u y)) := by
    rw [ribs,c.read]
    simp only [zero_smul,zero_add,ribbon_multiple]
  obtain ⟨J,K,L,H⟩ := d.constraint x y
    (fun i=>sub_eq_zero.mp ((sub_dotProduct _ _ _).symm.trans (e i (σ 0)))) σ
  rw [shared t σ,t₁,t₁,cut_sum,lift_full _ _ _ c,projected,t₂] at H
  have j := varied_target _ _ _ _ _ _ _ _ _ _ _ _ _ _ H
  rw [ribs,ribbon,tri_sub₁,tri_mul₁] at j
  unfold watch
  linear_combination j

end Visit

end Foam
