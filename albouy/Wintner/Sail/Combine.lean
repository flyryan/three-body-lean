module

public import Sail.Bins

@[expose] public section
noncomputable section
namespace Sail
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle interaction
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c d : ℝ}

def resolves (m : ι → ℝ) (u : Row ι ℝ) (L : Grid ι) (x : V ℝ) : Prop :=
  ∀ g∈bins m u, mixed g → L.Holds (rows m u g (angle u x))

lemma all_at (m : ι → ℝ) (W : Row ι ℝ) (k : Idx) (i : ι) :
    force m W i k=∑ j,interaction m W (fun i=>W i k) i j := by
  simp only [force,Finset.sum_apply,Pi.smul_apply,Pi.sub_apply,interaction,smul_eq_mul]

theorem compatible (e : Apart u) (i : L.res u=0)
    (f : L.Holds (angle u x)) (h : L.Holds (angle u y))
    (r : area L.o L.a L.c (angle u x) (angle u y)≠0)
    (a : L.Holds (angle (force m u) x)) (b : L.Holds (angle (force m u) y))
    (d : ∀ g∈bins m u,mixed g → cone (oneBin m u g) (angle u x) (angle u y))
    (v : cone (straightBin m u) (angle u x) (angle u y))
    (p : resolves m u L x) (j : resolves m u L y)
    (w : L.res W=0) : L.res (force m W)=0 := by
  have s := represent f h r i
  have o := represent f h r w
  rw [L.by_column]
  intro k
  have t := part s o e v (other a p) (other b j) k
  have l := collected (m:=m) (u:=u) (L:=L)
    (f:=interaction m W (fun i=>W i k))
    (fun g z n=>part s o e (d g z n) (p g z n) (j g z n) k)
  intro i
  have T := t i
  have B := l i
  simp only [Grid.err,all_at m W k,divide m u (interaction m W (fun i=>W i k))]
  unfold Grid.err actOn at T
  unfold Grid.err at B
  linear_combination T+B

end Sail
