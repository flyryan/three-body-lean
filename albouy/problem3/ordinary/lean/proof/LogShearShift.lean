import LogShearLeading

/-! Analytic expressions vanishing on the logarithmic ray vanish on every offset ray. -/
namespace Three.LogShear
noncomputable section
open Filter Topology Asymptotics
variable {n : ℕ} {t u : ℝ} {f : ℝ × ℝ → ℝ} {p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ}


theorem shift (a : AnalyticAt ℝ f 0) (e : ∀ᶠ t in atTop, f (sample t 0)=0)
    (s : ℝ) : ∀ᶠ t in atTop, f (sample t s)=0 := by
  obtain ⟨p,h⟩ := a
  filter_upwards [(near s).eventually h.eventually_hasSum] with t z
  rw [zero_add] at z
  apply z.unique
  have w : (fun n => p n (fun _ => sample t s))=0 := by
    funext n
    rw [scale_term,all_terms h e n (t+s),mul_zero]
    rfl
  rw [w]
  exact hasSum_zero

/-- A finite pole is allowed. The second parameter is logarithmic time. -/
def represented (F : ℝ → ℝ → ℝ) :=
  ∃ (n : ℕ) (f : ℝ × ℝ → ℝ), AnalyticAt ℝ f 0 ∧ ∀ s,
    ∀ᶠ t in atTop, f (sample t s)=(Real.exp (-t))^n*F s t

lemma represented.shift {F : ℝ → ℝ → ℝ} (a : represented F)
    (e : ∀ᶠ t in atTop, F 0 t=0) (s : ℝ) : ∀ᶠ t in atTop, F s t=0 := by
  obtain ⟨n,f,b,l⟩ := a
  have w : ∀ᶠ t in atTop,f (sample t 0)=0 := by
    filter_upwards [e,l 0] with t h v
    rw [v,h,mul_zero]
  filter_upwards [l s,LogShear.shift b w s] with t j k
  rw [j] at k
  exact (mul_eq_zero.mp k).resolve_left (pow_ne_zero _ (Real.exp_pos _).ne')

end
end Three.LogShear
