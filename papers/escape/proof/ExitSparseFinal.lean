import ExitSparseTwo

/-! No tail works for two-term tests if the support may vary. -/
namespace Three.ExitSparse
noncomputable section
open RealPhase
open Filter Topology Set PathForce TailKernel TailChart TailFlight TailPair LaunchChart ExitPlane ExitScalene RealPhase.Data
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {x : State} {I : Set ℝ} {z : ℝ → State} {p u : ℝ→Triple} {i j : Edge} {r R : ℝ → ℝ} {a b₀ : ℝ} {n : ℕ}


theorem two (c : Newton m I p u) (j₀ : ∀ᶠ t in atTop,t∈I)
    (h : Scalene v) (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v))
    (e : s∈I) (d : i≠j) (T : ℝ) (k : ℕ) :
    ∃ z∈I,T<z ∧ s<z ∧ (agree p s z i j k ∨ agree p s z j i k) := by
  obtain ⟨t,b,g,r⟩:=order c j₀ h l e d T
  rcases lt_or_gt_of_ne r with w|w
  · obtain ⟨z,f,o⟩:=again c j₀ h l e d g w k
    exact ⟨z,ExitEventually.after c.center j₀ e (g.trans f).le,b.trans f,g.trans f,Or.inl o⟩
  · have a:=(values c j₀ e i).2
    have a':=(values c j₀ e j).2
    have z₀ : read p j s/read p i s < read p j t/read p i t := by
      rw [div_lt_div_iff₀ (a s le_rfl) (a t g.le)]
      rw [div_lt_div_iff₀ (a' t g.le) (a' s le_rfl)] at w
      rwa [mul_comm (read p j s),mul_comm (read p j t)]
    obtain ⟨z,f,o⟩:=again c j₀ h l e d.symm g z₀ k
    exact ⟨z,ExitEventually.after c.center j₀ e (g.trans f).le,b.trans f,g.trans f,Or.inr o⟩

end
end Three.ExitSparse
