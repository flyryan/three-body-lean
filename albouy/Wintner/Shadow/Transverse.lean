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


local notation "P" => board (predicted m u) (surge m u (b-b'))
local notation "H" => board (inferred m u) (surgeRate m u (b-b'))
local notation "lift" => duoCol (col (angle b z)) 0

lemma across (m : ι→ℝ) (q : ℝ→Row ι ℝ) (z : V ℝ) (r : ℝ) {t : ℝ} (a : 0<t) :
    sheet (grav m (atScale q t)) (fun i=>height q z r i t)=t^3 • angle (force m (q t)) z := by
  funext i
  change tide m q z r i t=t^3*(force m (q t) i ⬝ᵥ z)
  rw [←vertical_force m q z r i a]
  field_simp

variable (e : ∀ i,u i ⬝ᵥ z=r) (p : ∀ i,b' i ⬝ᵥ z=b i ⬝ᵥ z)
include d e p

lemma up (σ : Label→ι) :
    PairV (fun t=>t^3 • row (force m (q t) ∘ σ) z)
      (fun t=>t^3 • row (force m (q' t) ∘ σ) z)
      (cut σ (sheet P lift)) := by
  have w := ((d.normal e p).action d.surge_pair).rewrite
    (f':=fun t=>t^3 • angle (force m (q t)) z)
    (g':=fun t=>t^3 • angle (force m (q' t)) z)
    ((eventually_gt_atTop 0).mono fun _ a=>across m q z r a)
    ((eventually_gt_atTop 0).mono fun _ a=>across m q' z r a)
  simpa only [slice,cut_scale] using w.projection σ

lemma down (σ : Label→ι) :
    PairV (fun t=>t^4 • cut σ (change m (q t) (v t) z))
      (fun t=>t^4 • cut σ (change m (q' t) (v' t) z))
      (cut σ (sheet H lift)) := by
  have a := ((d.normal e p).action d.surge_rate_pair).sum ((d.downward e p).action d.surge_pair)
  have w := a.rewrite (f':=fun t=>t^4 • change m (q t) (v t) z)
    (g':=fun t=>t^4 • change m (q' t) (v' t) z)
    ((eventually_gt_atTop 0).mono fun _ l=>across_d m q v z r l)
    ((eventually_gt_atTop 0).mono fun _ l=>across_d m q' v' z r l)
  have f (D : ι→ι→dp) : sheet D 0=0 := by funext i; simp [sheet]
  simpa only [cut_scale,f,add_zero] using w.projection σ

end Duo

end Shadow
