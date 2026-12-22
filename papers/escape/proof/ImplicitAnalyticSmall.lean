import ImplicitAnalyticSolve

/-! Analytic dependence and local uniqueness for a parameter times a nonlinear operator. -/
namespace Three.ImplicitAnalytic
noncomputable section
open Filter Topology
variable {P E Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem small {x : P} {b : P → E} {k : P → ℝ} {H : P × E → E}
    (u : AnalyticAt ℝ b x) (a : AnalyticAt ℝ k x) (z : k x=0)
    (h : AnalyticAt ℝ H (x,b x)) :
    ∃ w : P → E, AnalyticAt ℝ w x ∧ w x=b x ∧
      (∀ᶠ t in 𝓝 x, w t=b t+k t • H (t,w t)) ∧
      (∀ᶠ p in 𝓝 (x,b x), p.2=b p.1+k p.1 • H p → p.2=w p.1) := by
  let B := fun t => b t+k t • H (x,b x)
  let R := fun p : P × E => k p.1 • (H p-H (x,b x))
  have i : AnalyticAt ℝ B x := u.add (a.smul analyticAt_const)
  have v : B x=b x := by simp [B,z]
  have m : AnalyticAt ℝ (fun p : P × E => k p.1) (x,b x) := a.comp analyticAt_fst
  have j : AnalyticAt ℝ R (x,B x) := by
    rw [v]
    exact m.smul (h.sub analyticAt_const)
  have d : HasFDerivAt R (0 : P × E →L[ℝ] E) (x,B x) := by
    rw [v]
    exact flat_product m (h.sub analyticAt_const) z (sub_self _)
  obtain ⟨w,s,t,g,e⟩ := solve i j (by simp [R,z]) d
  rw [v] at t e
  have c (p : P × E) : B p.1+R p=b p.1+k p.1 • H p := by
    simp only [B,R,smul_sub]
    abel
  refine ⟨w,s,t,?_,?_⟩
  · exact g.mono fun y l => l.trans (c (y,w y))
  · exact e.mono fun y l r => l (r.trans (c y).symm)

end
end Three.ImplicitAnalytic
