module

public import Outbound.Primitive
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section
namespace ParabolicEscape
open Set Filter Topology Outbound
open scoped NNReal ContDiff
open Metric MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {h k : ℝ → E} {a d s t : ℝ}

def mean (n : ℕ) (h : ℝ → E) (s : ℝ) :=
  ∫ u in (0:ℝ)..1, u^n • h (s*u)

lemma mean_cont (n : ℕ) (c : ContinuousOn h (Icc 0 a)) (p : 0 ≤ a) :
    ContinuousOn (mean n h) (Icc 0 a) := by
  let f := IccExtend p (fun x => h x)
  have k : Continuous f := continuous_IccExtend_iff.mpr
    (continuousOn_iff_continuous_domRestrict.mp c)
  have Y : Continuous (mean n f) := by
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=fun t u : ℝ => u^n • f (t*u)) (by unfold Function.uncurry;fun_prop) _ _
  refine Y.continuousOn.congr ?_
  intro s u
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro x i
  have b : s*x∈Icc 0 a :=
    ⟨mul_nonneg u.1 i.1,(mul_le_of_le_one_right u.1 i.2).trans u.2⟩
  simp [f,IccExtend_of_mem _ _ b]

lemma mean_bound (n : ℕ) (p : 0≤s) (w : ∀ t∈Icc 0 s, ‖h t‖≤d) :
    ‖mean n h s‖≤d/((n:ℝ)+1) := by
  have b := intervalIntegral.norm_integral_le_of_norm_le
    (μ:=volume) (f:=fun u:ℝ=>u^n • h (s*u)) (g:=fun u=>u^n*d) zero_le_one
    (Eventually.of_forall fun t i=> by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg i.1.le _)]
      exact mul_le_mul_of_nonneg_left (w _ ⟨mul_nonneg p i.1.le,mul_le_of_le_one_right p i.2⟩)
        (pow_nonneg i.1.le _))
    (by apply Continuous.intervalIntegrable;fun_prop)
  rw [intervalIntegral.integral_mul_const,integral_pow,one_pow,zero_pow (by omega : n+1≠0)] at b
  exact b.trans (by ring_nf; exact le_rfl)

end ParabolicEscape
