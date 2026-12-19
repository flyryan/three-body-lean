module

public import Foam.Differ
public import Foam.Integral
public import Foam.Root

@[expose] public section
noncomputable section
namespace Foam
open Set Filter Topology Polynomial

local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
open Horizon
local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {z : ps} {a b : dp} {f g : ℝ → ℝ} {s t u v : ps}

variable {h q w : ℝ → ℝ} {r : ℝ}

private lemma second (p b s : ps) (θ : b= -p-tick p)
    (κ : b+s= -b-tick b) : δ (δ (px*(px*p)))=s := by
  subst b
  simp only [tick,Derivation.leibniz,PowerSeries.derivative_X,smul_eq_mul,
    PowerSeries.derivative_one,map_neg,map_sub,map_add] at κ ⊢
  linear_combination -κ

/-- No change at the first logarithmic residue in the normal direction. -/
theorem still (z : ps) (d : Normal q w h r) (l : Head h s) (j : Twice s) :
    Lifted z q (dual (pc r) 0) ∧ Lifted z (fun t => t*w t) 0 := by
  have m := d.lead_speed l.full
  obtain ⟨p,P⟩ := Layer.exists_layer (d.lead l.full)
  obtain ⟨b,W⟩ := Layer.exists_layer m
  have θ := P.derive W d.feed (by simpa using m.lim)
  rw [PowerSeries.derivative_C,zero_sub] at θ
  have v : ∀ᶠ t in atTop,HasDerivAt (fun x => x*w x) ((t*w t+h t/t)/t) t := by
    filter_upwards [d.vel,eventually_gt_atTop 0] with t ht e
    convert (hasDerivAt_id' t).mul ht using 1
    field_simp
  have κ := W.derive (W.add (Layer.shift l)) v (by
    simpa using (W.add (Layer.shift l)).top.lim)
  rw [map_zero,zero_sub] at κ
  have u : Stack (px*px*p) := by rw [mul_assoc]; exact j.result (second p b s θ κ)
  have y := qX.pack.mul qX.pack
  have n := mul_ne_zero (PowerSeries.X_ne_zero (R:=ℝ)) (PowerSeries.X_ne_zero (R:=ℝ))
  refine ⟨⟨(qC r).pack,p,P,Echo.clear u y n⟩,⟨.nil,b,W,Echo.clear ?_ y n⟩⟩
  have t := u.sub u.derive
  rw [tick_mul,tick_mul,show tick px=px*1 by rw [tick,PowerSeries.derivative_X]] at t
  rw [θ,show px*px*(-p-tick p)=px*px*p-(px*px*tick p+p*(px*(px*1)+px*(px*1))) by ring]
  exact t

end Foam
