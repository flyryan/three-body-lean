module

public import Horizon.Tail
public import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section
namespace ExitTest

open Set Filter Topology
variable {f g : ℝ → ℝ} {k : ℕ} {C b : ℝ}

def Shift (k : ℕ) (f g : ℝ → ℝ) :=
  ∀ᶠ t in atTop, HasDerivAt f ((g t + k * f t)/t) t

lemma weight_deriv {x : ℝ} (u : 0<x)
    (d : HasDerivAt f ((g x + k * f x)/x) x) :
    HasDerivAt (fun t => f t / t^k) (g x / x / x^k) x := by
  convert d.fun_div ((hasDerivAt_id' _).pow k) (pow_ne_zero k u.ne') using 1
  cases k with
  | zero => simp
  | succ k =>
    simp only [Pi.pow_apply,Nat.add_sub_cancel,pow_succ]
    field_simp
    ring

lemma weight_limit (d : Tendsto f atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun t => f t / t^k) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
    (show Tendsto (fun t => |f t|) atTop (𝓝 0) by simpa using d.abs)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  rw [Function.comp_apply,abs_div,abs_of_pos (pow_pos (zero_lt_one.trans_le ht) _)]
  exact div_le_self (abs_nonneg _) (one_le_pow₀ ht)

lemma back (w : 1 ≤ b) (n : 0≤C) (l : Tendsto f atTop (𝓝 0))
    (d : ∀ x ≥ b, HasDerivAt f ((g x + k * f x)/x) x)
    (e : ∀ x ≥ b, |g x| ≤ C / √x) :
    |f b| ≤ 2*C / √b := by
  have v : 0<b:=zero_lt_one.trans_le w
  let a:=2*C/b^k
  have p : 0 ≤ a:=by unfold a;positivity
  have m (x : ℝ) (u : b≤x) : ∃ h r : ℝ,
      HasDerivAt (fun y => f y / y^k) h x ∧
      HasDerivAt (fun y => -a * y^(-(1/2:ℝ))) r x ∧ |h|≤r := by
    have j := v.trans_le u
    refine ⟨_,_,weight_deriv j (d x u),Horizon.rescale x j _ _,?_⟩
    rw [abs_div,abs_div,abs_of_pos j,abs_of_pos (pow_pos j _),
      Real.rpow_neg j.le,←Real.sqrt_eq_rpow]
    calc
      _ ≤ C / √x / x / b^k := by
        gcongr
        exact e x u
      _ = _ := by
        unfold a
        field_simp
  have l₁ := ((weight_limit l k).sub_const (f b / b^k)).abs
  have l₂ : Tendsto (fun y : ℝ => -a*y^(-(1/2:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (show 0<(1/2:ℝ) by norm_num)).const_mul (-a)
  have y := le_of_tendsto_of_tendsto l₁ (l₂.sub_const (-a*b^(-(1/2:ℝ))))
    ((eventually_ge_atTop b).mono fun _ h => Horizon.difference m le_rfl h)
  rw [zero_sub,abs_neg,abs_div,abs_of_pos (pow_pos v _),zero_sub,neg_mul,neg_neg,
    Real.rpow_neg v.le,←Real.sqrt_eq_rpow] at y
  exact (div_le_div_iff_of_pos_right (pow_pos v k)).mp (by
    simpa only [a,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using y)

end ExitTest
