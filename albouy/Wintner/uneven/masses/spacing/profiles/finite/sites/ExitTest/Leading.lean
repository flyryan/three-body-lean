module

public import Horizon.Quick

@[expose] public section
noncomputable section
namespace ExitTest

open Set Filter Topology Polynomial

/-- Polynomial leading term in log t. Even after multiplication by an
arbitrary polynomial in log t, the remainder tends to zero. -/
def Lead (f : ℝ → ℝ) (p : ℝ[X]) : Prop :=
  ∀ a : ℝ[X], Tendsto (fun t => a.eval (Real.log t)*(f t - p.eval (Real.log t))) atTop (𝓝 0)

namespace Lead
variable {p q : ℝ[X]} {f g : ℝ → ℝ} {c : ℝ}

lemma exact (p : ℝ[X]) : Lead (fun t => p.eval (Real.log t)) p := by
  intro a
  simp

lemma fixed (c : ℝ) : Lead (fun _ => c) (C c) := by simpa using exact (C c)

lemma diff (a : Lead f p) :
    Tendsto (fun t => f t-p.eval (Real.log t)) atTop (𝓝 0) := by simpa using a 1

lemma add (a : Lead f p) (b : Lead g q) : Lead (fun t => f t + g t) (p+q) := by
  intro r
  have h:=(a r).add (b r)
  rw [zero_add] at h
  exact h.congr' (Eventually.of_forall fun t => by simp only [eval_add];ring)

lemma mul (a : Lead f p) (b : Lead g q) : Lead (fun t => f t * g t) (p*q) := by
  intro r
  have h:=(((a r).mul b.diff).add (a (r*q))).add (b (r*p))
  rw [zero_mul,zero_add,zero_add] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  simp only [eval_mul]
  ring

lemma quick (d : Horizon.Quick 1 (fun t=> f t-p.eval (Real.log t))) : Lead f p := by
  intro r
  have h:=(Horizon.beats r (r:=1/2) (by norm_num)).mul (show Tendsto _ _ _ from d)
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t w
  rw [pow_one,←Real.sqrt_eq_rpow]
  field_simp

lemma saved (d : Horizon.Quick 1 (fun t=> f t-c)) : Lead f (C c) := by
  apply quick
  simpa only [eval_C] using d

lemma slow (a : Lead f p) : Tendsto (fun t => f t / √t) atTop (𝓝 0) := by
  have h := (a.diff.div_atTop Real.tendsto_sqrt_atTop).add
    (Horizon.beats p (r:=1/2) (by norm_num))
  rw [zero_add] at h
  exact h.congr' (Eventually.of_forall fun t => by rw [←Real.sqrt_eq_rpow,←add_div,sub_add_cancel])

lemma zero (a : Lead f p) : Tendsto f atTop (𝓝 0) ↔ p=0 := by
  constructor
  · intro h
    exact Horizon.poly_zero (by simpa using h.sub a.diff)
  · intro e
    simpa only [e,eval_zero,sub_zero] using a.diff

end Lead

end ExitTest
