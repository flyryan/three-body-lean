module

public import ParabolicEscape.Average

@[expose] public section
noncomputable section
namespace ParabolicEscape
open Set Filter Topology Outbound
open scoped NNReal ContDiff
open Metric MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {h k : ℝ → E} {a d s t : ℝ}

omit [CompleteSpace E] in
lemma mean_integrable (n : ℕ) (c : ContinuousOn h (Icc 0 a)) (p : s ∈ Icc 0 a) :
    IntervalIntegrable (fun u : ℝ => u ^ n • h (s*u)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  refine (continuousOn_id.pow n).smul (c.comp (f:=fun u=>s*u) (by fun_prop) ?_)
  intro u i
  exact ⟨mul_nonneg p.1 i.1,(mul_le_of_le_one_right p.1 i.2).trans p.2⟩

omit [CompleteSpace E] in
lemma mean_gap (n : ℕ) (c : ContinuousOn h (Icc 0 a)) (e : ContinuousOn k (Icc 0 a))
    (p : s ∈ Icc 0 a) (w : ∀ t∈Icc 0 a, dist (h t) (k t)≤d) :
    dist (mean n h s) (mean n k s) ≤ d/((n:ℝ)+1) := by
  have b:=mean_bound (h:=fun t=>h t-k t) n p.1
    (d:=d) fun t i => by simpa only [dist_eq_norm] using w t (Icc_subset_Icc_right p.2 i)
  rw [dist_eq_norm,mean,mean,←intervalIntegral.integral_sub
    (mean_integrable n c p) (mean_integrable n e p)]
  simpa only [mean,smul_sub] using b

omit [CompleteSpace E] in
lemma mul_mean (n : ℕ) (h : ℝ→E) (s : ℝ) :
    s^(n+1) • mean n h s = integ (fun x => x^n • h x) s := by
  have e:=intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1) (fun x:ℝ=>x^n • h x) s
  rw [mul_zero,mul_one] at e
  rw [integ,←e,mean,pow_succ',mul_smul]
  simp_rw [mul_pow,mul_smul]
  rw [intervalIntegral.integral_smul]

lemma mean_diff (n : ℕ) (c : ContinuousOn h (Icc 0 a)) (p : s∈Ioo 0 a) :
    HasDerivAt (fun t=> t^(n+1) • mean n h t) (s^n • h s) s := by
  simp_rw [mul_mean]
  exact diff_integ ((continuousOn_id.pow n).smul c) p

end ParabolicEscape
