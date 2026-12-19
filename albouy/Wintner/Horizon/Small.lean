module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

/-- A remainder which is little-oh of the inverse n-th power. -/
def Tiny (n : ℕ) (f : ℝ → ℝ) : Prop := Tendsto (fun t => t^n * f t) atTop (𝓝 0)

variable {n m : ℕ} {f g : ℝ → ℝ} {b : ℝ}

lemma Tiny.congr (h : Tiny n f) (u : f =ᶠ[atTop] g) : Tiny n g :=
  Tendsto.congr' (u.mono fun _ e => by dsimp; rw [e]) h

lemma Tiny.add (h : Tiny n f) (k : Tiny n g) : Tiny n (fun t => f t + g t) := by
  simpa only [Tiny,mul_add,zero_add] using (show Tendsto _ _ _ from h).add k

lemma Tiny.sub (h : Tiny n f) (k : Tiny n g) : Tiny n (fun t => f t - g t) := by
  simpa only [Tiny,mul_sub,sub_zero] using (show Tendsto _ _ _ from h).sub k

lemma Tiny.mul (h : Tiny n f) (k : Tendsto g atTop (𝓝 b)) :
    Tiny n (fun t => f t * g t) := by
  simpa only [Tiny,mul_assoc,zero_mul] using (show Tendsto _ _ _ from h).mul k

lemma Tiny.desc (k : m≤n) (h : Tiny n f) : Tiny m f := by
  rcases eq_or_lt_of_le k with e | e
  · rwa [e]
  have x := (show Tendsto _ _ _ from h).div_atTop
    (tendsto_pow_atTop (α:=ℝ) (show n-m≠0 by omega))
  refine x.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have : t^n=t^m*t^(n-m) := by rw [← pow_add,Nat.add_sub_of_le e.le]
  rw [this]
  field_simp

lemma Tiny.lim (h : Tiny n f) : Tendsto f atTop (𝓝 0) := by
  simpa [Tiny] using h.desc (Nat.zero_le _)

lemma poly_zero {p : ℝ[X]} (h : Tendsto (fun t => p.eval (Real.log t)) atTop (𝓝 0)) :
    p=0 := by
  by_contra e
  have b := (isBigO_atTop_of_degree_le (1:ℝ[X]) p (by
    rw [degree_one]; exact zero_le_degree_iff.mpr e)).comp_tendsto Real.tendsto_log_atTop
  have t : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using b.trans_tendsto h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds t)

/-- Any positive power of t beats all powers of log t. -/
lemma beats (p : ℝ[X]) {r : ℝ} (hr : 0<r) :
    Tendsto (fun t => p.eval (Real.log t) / t ^ r) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q a b => simpa only [eval_add,add_div,add_zero] using a.add b
  | monomial i a =>
    have h := (isLittleO_log_rpow_rpow_atTop i hr).tendsto_div_nhds_zero.const_mul a
    simpa only [eval_monomial,Real.rpow_natCast,mul_div_assoc,mul_zero] using h

lemma late {i : ℕ} (e : n < i) (p : ℝ[X]) :
    Tiny n (fun t => p.eval (Real.log t) / t^i) := by
  refine (beats p (r:=((i-n:ℕ):ℝ)) (by exact_mod_cast Nat.sub_pos_of_lt e)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have : t^i=t^n*t^(i-n) := by rw [← pow_add,Nat.add_sub_of_le e.le]
  rw [Real.rpow_natCast,this]
  field_simp

end Horizon
