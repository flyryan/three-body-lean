module

public import Foam.Connection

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

namespace Visit
variable (d : Visit m I q v u b g)
include d
lemma pose_all (x : V ℝ) :
    Strip (denom g) (fun t=>angle (atScale q t) x)
      (duoCol (shifted m u x) (col (angle (dye m u g) x))) := d.pose x

lemma speeds (x : V ℝ) :
    Strip (denom g) (fun t=>angle (v t) x)
      (duoCol (col (angle u x)) 0) := d.motion x

lemma row_pos (x : V ℝ) (σ : Label→ι) :
    JetV (denom g) (fun t=>row (atScale q t ∘ σ) x)
      (couple (cut σ (shifted m u x)) (constV (cut σ (angle (dye m u g) x)))) := by
  simpa only [clip,cut_col,slice] using (d.pose_all x).projection σ

lemma row_speed (x : V ℝ) (σ : Label→ι) :
    JetV (denom g) (fun t=>row (v t ∘ σ) x)
      (couple (constV (cut σ (angle u x))) 0) := by
  simpa only [clip,cut_col,slice,clip_zero] using (d.speeds x).projection σ

variable (e : ∀ i,u i ⬝ᵥ z=r)
include e

lemma normal :
    Strip (denom g) (fun t i=>height q z r i t)
      (duoCol (col (angle b z)) 0) := d.rise e

lemma downward :
    Strip (denom g) (fun t i=>t*vert v z r i t) 0 :=
  d.fall e

lemma row_normal (σ : Label→ι) :
    JetV (denom g) (fun t=>row (q t ∘ σ) z)
      (couple (constV (cut σ (angle b z))) 0) := by
  have a := (d.normal e).projection σ
  rw [clip,cut_col,clip_zero] at a
  intro i
  simpa only [height,Beam.cut,sub_sub_sub_cancel_right,Function.comp_apply,row_entry'] using a i

lemma row_down (σ : Label→ι) :
    JetV (denom g) (fun t=>t • row (v t ∘ σ) z) 0 := by
  have a := (d.downward e).projection σ
  rw [clip_zero] at a
  intro i
  simpa only [vert,Beam.cut,←mul_sub,sub_sub_sub_cancel_right,Function.comp_apply,
    row_entry',Pi.smul_apply,smul_eq_mul] using a i

end Visit

end Foam

