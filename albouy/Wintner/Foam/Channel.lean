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

variable {h q w : ℝ → ℝ} {r a₀ c : ℝ}

/-- Project the first primitive onto the selected square-root class. The
scaled position picks up a constant variation. Its speed has none. -/
theorem channel {i : Profile} (B : Badge i) (d : Trend q w h r a₀)
    (x : Head (fun t => q t/t) (pc r - px*pc a₀)) (l : Head h s)
    (j : First (denom i) s c) :
    Lifted (denom i) (fun t => q t/t) (dual (pc r-px*pc a₀) (pc c)) ∧
    Lifted (denom i) w (dual (pc r) 0) := by
  have m := d.head_vel l.full
  obtain ⟨p,P⟩ := Layer.exists_layer x
  obtain ⟨b,W⟩ := Layer.exists_layer m
  have eq := W.derive (Layer.shift l) d.vel (by simpa using (Layer.shift l).top.lim)
  have u : Count (denom i) (-(px*b)) c := by
    apply j.result
    · rw [eq]
      simp only [map_neg,Derivation.leibniz,PowerSeries.derivative_X,smul_eq_mul,
        PowerSeries.derivative_C,tick]
      ring
    simp
  have v : ∀ᶠ t in atTop,HasDerivAt (fun x => q x/x) ((w t-q t/t)/t) t := by
    filter_upwards [d.pos,eventually_gt_atTop 0] with t ht e
    convert ht.div (hasDerivAt_id' t) e.ne' using 1
    field_simp
  have θ := P.derive (W.sub P) v (by simpa using d.limit.1.sub d.approach)
  have k : Pulse (denom i) p c := by
    have κ := u.sub (B.silent (qX.mul (qC a₀)))
    rw [sub_zero] at κ
    have z : px*tick p= -(px*b)-px*pc a₀ := by
      simp only [map_sub,Derivation.leibniz,PowerSeries.derivative_X,PowerSeries.derivative_C,
        smul_eq_mul] at θ
      linear_combination px*θ
    exact show Count (denom i) (px*tick p) c by rwa [z]
  refine ⟨⟨(qC r).pack.sub ((qX.mul (qC a₀)).pack),p,P,Echo.hit k⟩,
    ⟨(qC r).pack,b,W,Echo.clear ?_ qX.pack PowerSeries.X_ne_zero⟩⟩
  simpa only [neg_neg] using (u.stack (denominator B.valid) (nz B.valid)).neg

end Foam
