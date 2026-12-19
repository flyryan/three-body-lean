module

public import Inlet.Weighted

@[expose] public section
noncomputable section
namespace Inlet
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding cut Ready grav pivot_dot lever_dot angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r : ℝ} {i j : ι}
open Sail
variable {g : Profile} {n : V ℝ}
open Shadow
open Tide Reef Foam

local notation "bk" => PowerSeries (PowerSeries ℝ)
local notation "bc" => (PowerSeries.C (R:=ps))
local notation "bx" => (PowerSeries.X (R:=ps))
local notation "atₑ" => (PowerSeries.coeff (R:=ps))
local notation "cz" => PowerSeries ℂ
local notation "zc" => (PowerSeries.C (R:=ℂ))
local notation "zx" => (PowerSeries.X (R:=ℂ))
local notation "atₓ" => (PowerSeries.coeff (R:=ℂ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
variable {Q W : Row ι bk} {K : ι→ι→bk} {C D : ι→bk} {c : ℝ} {R : Graph}
variable {α : ℂ} {h : Profile} {F H : bk}
variable {J : Row ι ℂ} {A B : ℂ} {N : ℕ}
namespace Chart

variable (l : Chart q v Q W K)
include l

omit [Fintype ι] in
lemma row_pos (x : V ℝ) (σ : Label→ι) :
    showsV (fun t=>row (atScale q t ∘ σ) x) (cut σ (column Q x)) := by
  simpa only [slice] using (by_axis l.pos x).trim σ
omit [Fintype ι] in
lemma row_vel (x : V ℝ) (σ : Label→ι) :
    showsV (fun t=>row (v t ∘ σ) x) (cut σ (column W x)) := by
  simpa only [slice] using (by_axis l.vel x).trim σ

local notation "ℙ" => forceMatrix m K
local notation "H" => rateMatrix m Q W K
local notation "p" => (fun t=>grav m (atScale q t))
local notation "f" => (fun t=>Sail.rate m (atScale q t) (v t))

lemma row_acceleration (x : V ℝ) (σ : Label→ι) :
    showsV (fun t=>t^2 • row (Four.force m (q t) ∘ σ) x)
      (cut σ (sheet (forceMatrix m K) (column Q x))) := by
  have w := ((by_axis l.pos x).action (P:=fun t=>grav m (atScale q t)) (l.source m)).agree
    (g:=fun t=>t^2 • angle (Four.force m (q t)) x)
    ((eventually_gt_atTop 0).mono fun _ e=>along_scale m q x e)
  simpa only [slice,cut_scale] using w.trim σ

lemma row_jerk (x : V ℝ) (σ : Label→ι) :
    showsV (fun t=>t^3 • cut σ (change m (q t) (v t) x))
      (cut σ (sheet H (column Q x) + sheet ℙ (column W x))) := by
  have a := ((by_axis l.pos x).action (P:=f) (l.sourceRate m)).add
    ((by_axis l.vel x).action (P:=p) (l.source m))
  have w := a.agree (g:=fun t=>t^3 • change m (q t) (v t) x)
    ((eventually_gt_atTop 0).mono fun _ e=>along_d m q v x e)
  simpa only [cut_scale] using w.trim σ

variable (a : NormalChart q v z r C D)
include a

lemma up (σ : Label→ι) :
    showsV (fun t=>t^3 • row (Four.force m (q t) ∘ σ) z)
      (cut σ (sheet ℙ C)) := by
  have n : strip (fun t i=>height q z r i t) C := a.pos
  have w := (n.action (P:=p) (l.source m)).agree
    (g:=fun t=>t^3 • angle (Four.force m (q t)) z)
    ((eventually_gt_atTop 0).mono fun _ a=>Shadow.Duo.across m q z r a)
  simpa only [slice,cut_scale] using w.trim σ

lemma down (σ : Label→ι) :
    showsV (fun t=>t^4 • cut σ (change m (q t) (v t) z))
      (cut σ (sheet H C + sheet ℙ D)) := by
  have n : strip (fun t i=>height q z r i t) C := a.pos
  have d : strip (fun t i=>t*vert v z r i t) D := a.vel
  have v' := (n.action (P:=f) (l.sourceRate m)).add (d.action (P:=p) (l.source m))
  have w := v'.agree (g:=fun t=>t^4 • change m (q t) (v t) z)
    ((eventually_gt_atTop 0).mono fun _ l=>across_d m q v z r l)
  simpa only [cut_scale] using w.trim σ

end Chart

end Inlet
