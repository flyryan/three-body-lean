import ExitScaleneFinal

/-! Sampling at any cofinal family of logarithmic times. -/
namespace Three.ExitRare
noncomputable section
open Filter Topology Asymptotics LogShear Real
variable {p : FormalMultilinearSeries ℝ (ℝ×ℝ) ℝ} {f : ℝ×ℝ → ℝ}
  {w : ℝ→ℝ} {F : ℝ→ℝ→ℝ} {P Q : ℝ→ℝ} {s : ℝ}

open Polynomial

lemma poly (q : ℝ[X]) (r : Tendsto w atTop atTop)
    (h : Tendsto (fun t : ℝ => q.eval (w t)) atTop (𝓝 0)) :
    q=0 := by
  by_cases k : 0<q.degree
  · have a : Tendsto (fun t : ℝ => ‖w t‖) atTop atTop :=
      tendsto_atTop_mono (fun t => le_abs_self _) r
    have b := q.tendsto_norm_atTop k (z:=w) a
    exact ((not_tendsto_nhds_of_tendsto_atTop b _) h.norm).elim
  have e := eq_C_of_degree_le_zero (not_lt.mp k)
  rw [e] at h ⊢
  simp only [eval_C] at h
  have q' : q.coeff 0=0 := tendsto_nhds_unique tendsto_const_nhds h
  rw [q',map_zero]


lemma select {p : ℝ→Prop} (h : ∃ᶠ t in atTop,p t) :
    ∃ w : ℝ→ℝ,Tendsto w atTop atTop ∧ ∀ t,p (w t) := by
  have a : ∀ x:ℝ,∃ t,x≤t ∧ p t := by
    intro x
    by_contra! b
    exact h ((eventually_ge_atTop x).mono b)
  choose v k e using a
  exact ⟨v,tendsto_atTop_mono k tendsto_id,e⟩

end
end Three.ExitRare
