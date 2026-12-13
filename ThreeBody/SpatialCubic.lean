module

public import ThreeBody.SpatialChoice
public import Mathlib.Analysis.Calculus.LHopital

/-! # Quadratic separation in the lifted clock and a cubic zero of physical time -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

lemma gap_coefficient {f : ℝ → U} {v : U} (h : HasDerivAt f v t) (ht : f t = 0) :
    Tendsto (fun s => ‖f s‖^2 / (s-t)^2) (𝓝[≠] t) (𝓝 (‖v‖^2)) := by
  apply (h.tendsto_slope.norm.pow 2).congr'
  filter_upwards with s
  rw [slope_def_module,ht,sub_zero,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow]
  ring

lemma clock_coefficient {g τ q : ℝ → ℝ}
    (hτ : ∀ s, HasDerivAt τ (g s * q s) s) (hg : ContinuousAt g t)
    (hq : Tendsto (fun s => q s/(s-t)^2) (𝓝[≠] t) (𝓝 a)) :
    Tendsto (fun s => (τ s-τ t)/(s-t)^3) (𝓝[≠] t) (𝓝 (g t * a/3)) := by
  have h (s : ℝ) : HasDerivAt (fun s => (s-t)^3) (3*(s-t)^2) s := by
    simpa only [Nat.cast_ofNat,Nat.reduceSub,mul_one,Pi.pow_apply] using!
      ((hasDerivAt_id' s).sub_const t).pow 3
  apply HasDerivAt.lhopital_zero_nhdsNE (Eventually.of_forall fun s =>
    (hτ s).sub_const (τ t)) (Eventually.of_forall h)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hn := sub_ne_zero.mpr (show s ≠ t from hs)
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hn)
  · simpa only [sub_self] using ((hτ t).continuousAt.tendsto.sub_const (τ t)).mono_left
      (nhdsWithin_le_nhds (s := {t}ᶜ))
  · simpa only [sub_self,zero_pow (by decide : 3 ≠ 0)] using
      (h t).continuousAt.continuousWithinAt (s := {t}ᶜ) |>.tendsto
  apply ((hg.continuousWithinAt.tendsto.mul hq).div_const 3).congr'
  filter_upwards with s
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem cubic_law {f : ℝ → U} {v : U} {g τ : ℝ → ℝ}
    (h : HasDerivAt f v t) (ht : f t = 0) (hg : ContinuousAt g t) (hp : 0 < g t)
    (hv : ‖v‖^2 = (g t)^2 * c) (hc : 0 < c)
    (hτ : ∀ s, HasDerivAt τ (g s * ‖f s‖^2) s) :
    Tendsto (fun s => (‖f s‖^2)^3/(τ s-τ t)^2) (𝓝[≠] t) (𝓝 (9*c)) := by
  have hr := gap_coefficient h ht
  rw [hv] at hr
  have hk := clock_coefficient (q := fun s => ‖f s‖^2) hτ hg hr
  have hh := (hr.pow 3).div (hk.pow 2) (by positivity)
  have he : ((g t)^2*c)^3 / (g t * ((g t)^2*c) / 3)^2 = 9*c := by field_simp; ring
  rw [he] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hn := sub_ne_zero.mpr (show s ≠ t from hs)
  simp only [div_pow,←pow_mul]
  norm_num
  rw [div_div_div_cancel_right₀ (pow_ne_zero _ hn)]

end ThreeBody.Space
