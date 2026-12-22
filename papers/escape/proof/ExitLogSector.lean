import ExitFlightFinal

/-! An analytic identity on a logarithmic arc holds throughout a punctured neighborhood. -/
namespace Three.ExitLog
noncomputable section
open RealPhase (Point Data edgeAt edge_deriv)
open Filter Topology PathForce TailKernel TailChart TailFlight ExitPlane ExitVariation ExitFlight
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {h u : Params → Track} {F : ℝ × ℝ → ℝ} {z : ℝ × ℝ} {X : ℝ × ℝ → Point}


lemma all (a : AnalyticAt ℝ F 0) (e : ∀ᶠ t in atTop, F (LogShear.sample t 0)=0) :
    ∀ᶠ z in 𝓝 (0:ℝ × ℝ), z.1≠0 → F z=0 := by
  obtain ⟨p,h⟩:=a
  have g:=LogShear.all_terms h e
  filter_upwards [h.eventually_hasSum] with z hz u
  rw [zero_add] at hz
  apply hz.unique
  have r : z.1 • LogShear.slope (z.2/z.1)=z := by
    rw [LogShear.slope,Prod.smul_mk,smul_eq_mul,smul_eq_mul,mul_one,mul_div_cancel₀ _ u]
  have q : (fun n=>p n (fun _=>z))=0 := by
    funext n
    have w:=(p n).map_smul_univ (fun _ : Fin n=>z.1) (fun _=>LogShear.slope (z.2/z.1))
    simp only [r,g,smul_zero] at w
    exact w
  rw [q]
  exact hasSum_zero

end
end Three.ExitLog
