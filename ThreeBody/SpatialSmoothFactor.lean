module

public import ThreeBody.SpatialSmoothContinuity

/-! # The effect of changing both the pass and the launch -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Variation

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x y v : X} {w η ε δ B K L M R : ℝ} {F : X → X} {z : ℝ → ℝ → X}
  {k l b T s t : ℝ}
open Burrau (moment)
open Tilt (mass axis base normal)
open RadialPhase (reaction)
variable {p q r a : ℝ} {φ : ℝ → ℝ}

/-- A continuous-limit convention on the diagonal. The value is only
used when the two inputs are identical. -/
def factor (f : ℝ → ℝ) (d a b : ℝ) := if a=b then d else (f a-f b)/(a-b)

lemma factor_apply (f : ℝ → ℝ) (d a b : ℝ) :
    factor f d a b * (a-b) = f a-f b := by
  by_cases h : a = b
  · simp [h]
  rw [factor,ite_eq_right h,div_mul_cancel₀ _ (sub_ne_zero.mpr h)]

lemma factor_limit {ι : Type} {l : Filter ι} {a b : ι → ℝ} {f : ℝ → ℝ}
    (hf : HasStrictDerivAt f r k) (ha : Tendsto a l (𝓝 k)) (hb : Tendsto b l (𝓝 k)) :
    Tendsto (fun i => factor f r (a i) (b i)) l (𝓝 r) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hh := eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp (strict.mp hf) ε he)
  filter_upwards [(ha.prodMk_nhds hb).eventually hh] with i hi
  by_cases h : a i=b i
  · simpa [factor,h] using he
  rw [factor,ite_eq_right h]
  simpa only [quot,smul_eq_mul,inv_mul_eq_div,Function.comp_apply] using hi h

def passSpin (φ : ℝ → ℝ) (n : ℕ) (k : ℝ) := measure n (φ k) k

lemma factor_error (H : Curve φ) (n : ℕ) (d : ℝ) (hk : |k| ≤ 1/100) (hl : |l| ≤ 1/100) :
    |factor (passSpin φ n) d k l - factor (finalSpin φ) d k l| ≤ 4/Sweep.widthAt n := by
  have hw := Sweep.width_pos n
  by_cases h : k = l
  · simp only [factor,h,ite_true,sub_self,abs_zero]
    positivity
  rw [factor,ite_eq_right h,factor,ite_eq_right h,←sub_div,abs_div,div_le_iff₀
    (abs_pos.mpr (sub_ne_zero.mpr h)),div_mul_eq_mul_div]
  exact (H.response n hk hl).2

lemma width_grows : Tendsto Sweep.widthAt atTop atTop :=
  tendsto_atTop_add_const_left _ _
    ((tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop
      (by norm_num : (0:ℝ) < 9/20))

theorem two_launches (H : Curve φ) (hk : |k| < 1/100) (hv : ContDiffAt ℝ 1 φ k)
    {u v : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 k)) (hw : Tendsto v atTop (𝓝 k)) :
    let d := deriv (finalSpin φ) k
    Tendsto (fun n => factor (passSpin φ n) d (u n) (v n)) atTop (𝓝 d) := by
  intro d
  have hh := factor_limit (derivative H hk hv) hu hw
  have hzero : Tendsto (fun n => factor (passSpin φ n) d (u n) (v n) -
      factor (finalSpin φ) d (u n) (v n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (width_grows.const_div_atTop 4)
    filter_upwards [hu.eventually (interior hk),hw.eventually (interior hk)] with n h₁ h₂
    rw [Real.norm_eq_abs]
    exact factor_error H n d h₁ h₂
  simpa only [sub_add_cancel,zero_add,d] using (hzero.add hh)

end Tidal.Shooting.Slow.Variation

end ThreeBody.Space
