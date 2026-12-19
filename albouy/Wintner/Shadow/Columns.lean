module

public import Shadow.Lead
public import Shadow.Passage

@[expose] public section
noncomputable section
namespace Shadow
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c : ℝ} {k : ℝ}

open Sail

local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {q' v' : ℝ → Row ι ℝ} {b' : Row ι ℝ} {n : V ℝ}

namespace Duo
variable (d : Duo m I q v q' v' u b b')
include d

lemma pose_all (x : V ℝ) :
    JointColumn (fun t=>angle (atScale q t) x) (fun t=>angle (atScale q' t) x)
      (duoCol (shifted m u x) (col (angle (b-b') x))) := d.pose x

lemma speeds (x : V ℝ) :
    JointColumn (fun t=>angle (v t) x) (fun t=>angle (v' t) x)
      (duoCol (col (angle u x)) 0) := d.motion x

lemma row_pos (x : V ℝ) (σ : Label→ι) :
    PairV (fun t=>row (atScale q t ∘ σ) x) (fun t=>row (atScale q' t ∘ σ) x)
      (couple (cut σ (shifted m u x)) (constV (cut σ (angle (b-b') x)))) := by
  simpa only [clip,cut_col,slice] using (d.pose_all x).projection σ

lemma row_speed (x : V ℝ) (σ : Label→ι) :
    PairV (fun t=>row (v t ∘ σ) x) (fun t=>row (v' t ∘ σ) x)
      (couple (constV (cut σ (angle u x))) 0) := by
  simpa only [clip,cut_col,slice,clip_zero] using (d.speeds x).projection σ

variable (e : ∀ i,u i ⬝ᵥ z=r) (p : ∀ i,b' i ⬝ᵥ z=b i ⬝ᵥ z)
include e p

lemma normal :
    JointColumn (fun t i=>height q z r i t) (fun t i=>height q' z r i t)
      (duoCol (col (angle b z)) 0) := d.rise e p

lemma downward :
    JointColumn (fun t i=>t*vert v z r i t) (fun t i=>t*vert v' z r i t) 0 :=
  d.fall e p

lemma row_normal (σ : Label→ι) :
    PairV (fun t=>row (q t ∘ σ) z) (fun t=>row (q' t ∘ σ) z)
      (couple (constV (cut σ (angle b z))) 0) := by
  have a := (d.normal e p).projection σ
  rw [clip,cut_col,clip_zero] at a
  intro i
  simpa only [height,Beam.cut,sub_sub_sub_cancel_right,Function.comp_apply,row_entry'] using a i

lemma row_down (σ : Label→ι) :
    PairV (fun t=>t • row (v t ∘ σ) z) (fun t=>t • row (v' t ∘ σ) z) 0 := by
  have a := (d.downward e p).projection σ
  rw [clip_zero] at a
  intro i
  simpa only [vert,Beam.cut,←mul_sub,sub_sub_sub_cancel_right,Function.comp_apply,
    row_entry',Pi.smul_apply,smul_eq_mul] using a i

end Duo

end Shadow
