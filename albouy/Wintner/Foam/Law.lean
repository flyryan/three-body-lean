module

public import Foam.Chart
public import Foam.Weigh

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
local notation "P" => board (predicted m u) (surge m u (dye m u g))
local notation "H" => board (inferred m u) (surgeRate m u (dye m u g))
local notation "lift" => duoCol (col (angle b z)) 0

lemma acceleration (x : V ℝ) (σ : Label→ι) :
    JetV (denom g) (fun t=>t^2 • row (force m (q t) ∘ σ) x)
      (cut σ (sheet P (duoCol (shifted m u x) (col (angle (dye m u g) x))))) := by
  have h := ((d.pose_all x).action d.surge_pair).rewrite
    (f':=fun t=>t^2 • angle (force m (q t)) x)
    ((eventually_gt_atTop 0).mono fun _ e=>along_scale m q x e)
  simpa only [slice,cut_scale] using h.projection σ

lemma jerk (x : V ℝ) (σ : Label→ι) :
    JetV (denom g) (fun t=>t^3 • cut σ (change m (q t) (v t) x))
      (cut σ (sheet H (duoCol (shifted m u x) (col (angle (dye m u g) x)))+
        sheet P (duoCol (col (angle u x)) 0))) := by
  have a := ((d.pose_all x).action d.surge_rate_pair).sum ((d.speeds x).action d.surge_pair)
  have w := a.rewrite (f':=fun t=>t^3 • change m (q t) (v t) x)
    ((eventually_gt_atTop 0).mono fun _ e=>along_d m q v x e)
  simpa only [cut_scale] using w.projection σ

variable (e : ∀ i,u i ⬝ᵥ z=r)
include e

lemma up (σ : Label→ι) :
    JetV (denom g) (fun t=>t^3 • row (force m (q t) ∘ σ) z)
      (cut σ (sheet P lift)) := by
  have w := ((d.normal e).action d.surge_pair).rewrite
    (f':=fun t=>t^3 • angle (force m (q t)) z)
    ((eventually_gt_atTop 0).mono fun _ a=>Shadow.Duo.across m q z r a)
  simpa only [slice,cut_scale] using w.projection σ

lemma down (σ : Label→ι) :
    JetV (denom g) (fun t=>t^4 • cut σ (change m (q t) (v t) z))
      (cut σ (sheet H lift)) := by
  have a := ((d.normal e).action d.surge_rate_pair).sum ((d.downward e).action d.surge_pair)
  have w := a.rewrite (f':=fun t=>t^4 • change m (q t) (v t) z)
    ((eventually_gt_atTop 0).mono fun _ l=>across_d m q v z r l)
  have f (W : ι→ι→dp) : sheet W 0=0 := by funext i; simp [sheet]
  simpa only [cut_scale,f,add_zero] using w.projection σ

omit e

lemma constraint (x y : V ℝ) (e : ∀ i,u i ⬝ᵥ z=r)
    (σ : Label→ι) :
    ∃ J K L : V dp, Horizon.weighted 0
      (couple (cut σ (shifted m u x)) (constV (cut σ (angle (dye m u g) x))))
      (couple (cut σ (shifted m u y)) (constV (cut σ (angle (dye m u g) y))))
      (couple (constV (cut σ (angle b z))) 0)
      (couple (constV (cut σ (angle u x))) 0)
      (couple (constV (cut σ (angle u y))) 0) 0 J K
      (cut σ (sheet P lift)) L
      (cut σ (sheet H (duoCol (shifted m u y) (col (angle (dye m u g) y)))+
        sheet P (duoCol (col (angle u y)) 0)))
      (cut σ (sheet H lift))=0 := by
  refine ⟨_,_,_,(weighted_jet (d.row_pos x σ) (d.row_pos y σ) (d.row_normal e σ)
    (d.row_speed x σ) (d.row_speed y σ) (d.row_down e σ)
    (d.acceleration x σ) (d.acceleration y σ) (d.up e σ)
    (d.jerk x σ) (d.jerk y σ) (d.down e σ)).zero (denominator d.test.valid) (nz d.test.valid)
    (Shadow.weighted_end d.first d.flat σ x y z)⟩

end Visit

end Foam
