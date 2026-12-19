module

public import Shadow.Columns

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

local notation "P" => board (predicted m u) (surge m u (b-b'))
local notation "H" => board (inferred m u) (surgeRate m u (b-b'))
local notation "lift" => duoCol (col (angle b z)) 0

lemma acceleration (x : V ℝ) (σ : Label→ι) :
    PairV (fun t=>t^2 • row (force m (q t) ∘ σ) x)
      (fun t=>t^2 • row (force m (q' t) ∘ σ) x)
      (cut σ (sheet P (duoCol (shifted m u x) (col (angle (b-b') x))))) := by
  have h := ((d.pose_all x).action d.surge_pair).rewrite
    (f':=fun t=>t^2 • angle (force m (q t)) x)
    (g':=fun t=>t^2 • angle (force m (q' t)) x)
    ((eventually_gt_atTop 0).mono fun _ e=>along_scale m q x e)
    ((eventually_gt_atTop 0).mono fun _ e=>along_scale m q' x e)
  simpa only [slice,cut_scale] using h.projection σ

lemma jerk (x : V ℝ) (σ : Label→ι) :
    PairV (fun t=>t^3 • cut σ (change m (q t) (v t) x))
      (fun t=>t^3 • cut σ (change m (q' t) (v' t) x))
      (cut σ (sheet H (duoCol (shifted m u x) (col (angle (b-b') x)))+
        sheet P (duoCol (col (angle u x)) 0))) := by
  have a := ((d.pose_all x).action d.surge_rate_pair).sum ((d.speeds x).action d.surge_pair)
  have w := a.rewrite (f':=fun t=>t^3 • change m (q t) (v t) x)
    (g':=fun t=>t^3 • change m (q' t) (v' t) x)
    ((eventually_gt_atTop 0).mono fun _ e=>along_d m q v x e)
    ((eventually_gt_atTop 0).mono fun _ e=>along_d m q' v' x e)
  simpa only [cut_scale] using w.projection σ

end Duo

end Shadow
