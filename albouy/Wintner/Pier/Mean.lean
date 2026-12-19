module

public import Pier.Root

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

variable {f u v r s w : ℝ → ℝ}
open TrivSqZeroExt


def mean (x y : ℝ) := (2*(x*x+x*y+y*y)*x*x*y*y)/(3*(x+y))

lemma mean_eq {x y : ℝ} (h : 0 < x) (k : 0 < y) :
    3*(x+y)*mean x y-2*(x*x+x*y+y*y)*x*x*y*y=0 := by
  unfold mean
  field_simp
  ring

lemma paired {a b : ℝ} (x : 0<a) (y : 0<b) :
    (rr a)^3 - (rr b)^3 = -(3/2) * (a-b) * mean (rr a) (rr b) := by
  have i : (rr a)^2*a=1 := rr_eq x
  have j : (rr b)^2*b=1 := rr_eq y
  have ha : 0<rr a := by unfold rr; positivity
  have hb : 0<rr b := by unfold rr; positivity
  apply mul_left_cancel₀ (show 3*(rr a+rr b)≠0 by positivity)
  linear_combination (3/2*(a-b))*mean_eq ha hb+
    (3*(rr a*rr a+rr a*rr b+rr b*rr b)*rr b^2)*i -
    (3*(rr a*rr a+rr a*rr b+rr b*rr b)*rr a^2)*j

lemma mean_head (d : BranchOK g)
    (i : Head f (invr g)) (j : Head u (invr g)) :
    Head (fun t=>mean (f t) (u t)) (invr g^5) := by
  have k : Tendsto f atTop (𝓝 1) := by
    have q := congrArg (PowerSeries.constantCoeff (R:=ℝ)) d.inverse
    rw [map_mul,d.initial,one_mul,map_one] at q
    simpa only [q] using i.lim
  have l : Tendsto u atTop (𝓝 1) := by
    rw [tendsto_nhds_unique k i.lim]
    exact j.lim
  have b := (head_const 3).mul (i.add j)
  have c := (head_const 2).mul (((i.mul i).add (i.mul j)).add (j.mul j))
    |>.mul i |>.mul i |>.mul j |>.mul j
  have w : Full (fun t=>(3*(f t+u t))⁻¹) := fun n=>
    (b.full n).inverse ((k.add l).const_mul 3) (by norm_num)
  obtain ⟨Q,t⟩ := Head.exists_head w
  have r := c.mul t
  have m := ((b.mul r).sub c).zero (by
    filter_upwards [k.eventually (lt_mem_nhds zero_lt_one),
      l.eventually (lt_mem_nhds zero_lt_one)] with x h v
    simpa only [mean,div_eq_mul_inv] using mean_eq h v)
  simp only [map_ofNat] at m r
  convert r using 1
  · funext x;rw [mean,div_eq_mul_inv]
  apply mul_left_cancel₀ (mul_ne_zero (nz_nat (n:=6) (by decide)) (nz_root d))
  norm_num only [Nat.cast_ofNat]
  linear_combination -m

end Pier
