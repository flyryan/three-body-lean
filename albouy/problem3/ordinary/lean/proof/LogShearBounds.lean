import LogShearPolynomial

/-! The exponential factor beats every power of the slope. -/
namespace Three.LogShear
noncomputable section
open Filter Topology Asymptotics
variable {n : ℕ} {t u : ℝ} {f : ℝ × ℝ → ℝ} {p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ}


open Real

lemma near (s : ℝ) : Tendsto (fun t => sample t s) atTop (𝓝 0) := by
  have a : Tendsto (fun t : ℝ => exp (-t)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have b : Tendsto (fun t : ℝ => t * exp (-t)) atTop (𝓝 0) := by
    simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have c : Tendsto (fun t => t * exp (-t) + s * exp (-t)) atTop (𝓝 0) := by
    simpa using b.add (a.const_mul s)
  have d : Tendsto (fun t => (exp (-t),t * exp (-t) + s * exp (-t))) atTop (𝓝 (0,0)) :=
    a.prodMk_nhds c
  convert d using 1
  funext t
  simp [sample,slope,Prod.smul_mk,add_mul,mul_comm]

lemma norm_sample (k : 1≤t) : ‖sample t 0‖=exp (-t)*t := by
  have v : 0≤t := zero_le_one.trans k
  rw [sample,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _),slope,Prod.norm_def]
  simp only [add_zero,norm_one,Real.norm_eq_abs,abs_of_nonneg v,max_eq_right k]

lemma divide (n : ℕ) :
    Tendsto (fun t => ‖sample t 0‖^(n+1)/(exp (-t))^n) atTop (𝓝 0) := by
  apply (tendsto_pow_mul_exp_neg_atTop_nhds_zero (n+1)).congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t k
  rw [norm_sample k,mul_pow,pow_succ (exp _)]
  have nz : exp (-t)^n≠0 := pow_ne_zero _ (exp_pos _).ne'
  exact (eq_div_iff nz).mpr (by ring)

lemma scale_term (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ) (n : ℕ) (t s : ℝ) :
    p n (fun _ => sample t s)=exp (-t)^n * p n (fun _ => slope (t+s)) := by
  simpa [sample,Finset.prod_const,Finset.card_fin] using
    (p n).map_smul_univ (fun _ : Fin n => exp (-t)) (fun _ => slope (t+s))

end
end Three.LogShear
