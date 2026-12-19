module

public import Pier.Block

@[expose] public section
noncomputable section
namespace Pier
open Set Filter Topology Polynomial

local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
open Horizon Foam
open scoped Classical
variable {g : Profile} {a k : ℝ} {F G H R B U V : ps}

variable {P B N R S : Block} {β γ : ℝ} {f : ℝ → ℝ}

variable (d : Start P B N a k β γ) (e : Drift B N R S γ)

lemma drop {f : ℝ → ℝ} (h : Head (fun t => t*f t) F) : Head f 0 := by
  refine h.full.shift.congr ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t e
  exact mul_div_cancel_left₀ _ e.ne'

include d
lemma table {r : ℝ → ℝ} {r₁ r₂ r₃ r₄ : ps}
    (b : Head (fun t=>r t * B.x t) r₁)
    (h : Head (fun t=>r t * (t*N.x t)) r₂)
    (f : Head (fun t=>r t * (t*B.z t)) r₃)
    (z : Head (fun t=>r t * (t^2*N.z t)) r₄) :
    ray a * (r₃ - ray k*r₄) = r₁-ray k*r₂ := by
  have y := ((d.pxs.mul ((d.bys.mul z).sub (f.mul d.nys))).sub
    (d.pys.mul ((b.mul (drop d.nzs)).sub (f.mul (drop d.nxs).full.shift)))).add
    (d.pzs.mul ((b.mul d.nys).sub (d.bys.mul h)))
  have v := Head.zero y (by
    filter_upwards [d.plane,eventually_gt_atTop (0:ℝ)] with t w p
    rw [←mul_zero (r t),←w]
    field_simp)
  simp only [mul_zero,sub_zero,mul_one,one_mul] at v
  linear_combination -v

include e
lemma lower (s : Head (fun t=>t*S.y t) 0) :
    Head (fun t=>t*B.z t) 0 ∧ Head (fun t=>t^2*N.z t) 0 := by
  obtain ⟨A,i⟩ := e.zz
  constructor
  · have w := (e.zx.mul d.bxs).add (s.mul d.bys) |>.add (i.mul d.bzs)
    simp only [zero_mul,mul_zero,zero_add] at w
    have j := e.bz.zero (n:=1) (by decide) (w.congr (by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t h
      dsimp only [Block.act]
      norm_num
      field_simp))
    simpa only [pow_one] using j
  have w := (e.zx.mul d.nxs).add (s.mul d.nys) |>.add (i.mul d.nzs)
  simp only [zero_mul,mul_zero,zero_add] at w
  exact e.nz.zero (n:=2) (by decide) (w.congr (Eventually.of_forall fun t=>by
    dsimp only [Block.act]
    norm_num
    ring))

lemma vanish (s : Head (fun t=>t*S.y t) 0) : γ=0 := by
  obtain ⟨f,z⟩ := lower d e s
  have v := table (r:=fun _=>1) d (by simpa only [one_mul] using d.bxs :
    Head (fun t => 1*B.x t) (pc γ)) (by simpa only [one_mul] using d.nxs :
    Head (fun t => 1*(t*N.x t)) 0) (by simpa only [one_mul] using f :
    Head (fun t => 1*(t*B.z t)) 0) (by simpa only [one_mul] using z :
    Head (fun t => 1*(t^2*N.z t)) 0)
  simp only [mul_zero,sub_zero] at v
  apply PowerSeries.C_injective
  rw [map_zero,v]

end Pier
