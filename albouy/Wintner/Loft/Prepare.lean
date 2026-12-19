module

public import Loft.Form

@[expose] public section
noncomputable section
namespace Loft
open Set Filter Topology Polynomial

local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
open Horizon Foam Pier
open scoped Classical
variable {g : Profile} {a k : ℝ} {F G H R B U V : ps}

variable {P B N R S : Block} {β γ : ℝ} {f : ℝ → ℝ}

variable (d : Start P B N a k β γ) (e : Drift B N R S γ)

variable {c x y z h : ℝ}

include d
lemma ready (c : ℝ) : Ready (metric c P B N) a k (tilt a k β γ) := by
  have nx := drop d.nxs
  have nz := drop d.nzs
  have c₀ := head_const c
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have h := ((d.pxs.mul d.pxs).add (d.bxs.full.shift.mul d.bxs.full.shift)).add (c₀.mul (nx.full.shift.mul nx.full.shift))
    simp at h
    rw [sq]
    refine h.congr ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t k
    dsimp only [metric,scalar]
    field_simp
  · have h := ((d.pys.full.shift.mul d.pys.full.shift).add (d.bys.mul d.bys)).add (c₀.mul (d.nys.full.shift.mul d.nys.full.shift))
    simp at h
    rw [sq]
    refine h.congr ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t k
    dsimp only [metric,scalar]
    field_simp
  · have h := ((d.pzs.full.shift.mul d.pzs).add (d.bzs.full.shift.mul d.bzs)).add (c₀.mul (nz.full.shift.mul nz))
    simp at h
    refine h.congr ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t k
    dsimp only [metric,scalar]
    field_simp
  · have h := ((d.pys.mul d.pxs).add (d.bxs.mul d.bys)).add (c₀.mul (nx.full.shift.mul d.nys))
    simp at h
    refine h.congr ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t k
    dsimp only [metric,scalar]
    field_simp
  · have h := ((d.pys.full.shift.mul d.pzs).add (d.bys.mul d.bzs)).add (c₀.mul (d.nys.full.shift.mul nz))
    simp at h
    refine h.congr ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t k
    dsimp only [metric,scalar]
    field_simp
  · have h := ((d.pxs.mul d.pzs).add (d.bxs.full.shift.mul d.bzs)).add (c₀.mul (nx.full.shift.mul nz))
    simp at h
    refine h.congr ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t k
    dsimp only [metric,scalar]
    field_simp

include e
lemma second_l (c : ℝ) (h : Head (fun t=>t*S.y t) 0) :
    Head (fun t=>t^2*(metric c P B N).l t) (pc β) := by
  have w := ((d.pys.mul d.pzs).add (d.bys.mul (lower d e h).1)).add
    ((head_const c).mul (d.nys.mul (drop d.nzs)))
  simp only [mul_one,mul_zero,add_zero] at w
  refine w.congr ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t k
  dsimp only [metric,scalar]
  field_simp

end Loft

