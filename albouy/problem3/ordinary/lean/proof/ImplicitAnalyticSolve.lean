import ImplicitAnalyticLocal

/-! Implicit equation when the nonlinear remainder and its derivative vanish at the base point. -/
namespace Three.ImplicitAnalytic
noncomputable section
open Filter Topology
variable {P E Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem solve {x : P} {b : P → E} {R : P × E → E}
    (u : AnalyticAt ℝ b x)
    (a : AnalyticAt ℝ R (x,b x)) (v : R (x,b x)=0)
    (d : HasFDerivAt R (0 : P × E →L[ℝ] E) (x,b x)) :
    ∃ w : P → E, AnalyticAt ℝ w x ∧ w x=b x ∧
      (∀ᶠ t in 𝓝 x, w t=b t+R (t,w t)) ∧
      (∀ᶠ p in 𝓝 (x,b x), p.2=b p.1+R p → p.2=w p.1) := by
  let F : P × E → P × E := fun p => p - ((0:P),R p)
  let t : P → P × E := fun p => (p,b p)
  have y : F (x,b x)=(x,b x) := by simp [F,v]
  have j : AnalyticAt ℝ F (x,b x) := analyticAt_id.sub (analyticAt_const.prod a)
  have h : HasFDerivAt F (ContinuousLinearEquiv.refl ℝ (P × E)).toContinuousLinearMap (x,b x) := by
    have k := (hasFDerivAt_const (𝕜:=ℝ) (0:P) (x,b x)).prodMk d
    have q := (hasFDerivAt_id (𝕜:=ℝ) (x,b x)).sub k
    have g : (0 : P × E →L[ℝ] P).prod (0 : P × E →L[ℝ] E) = 0 := by
      apply ContinuousLinearMap.ext
      intro z
      rfl
    rw [g,sub_zero] at q
    exact q
  obtain ⟨G,s,r,e,l⟩ := inverse j _ h
  rw [y] at s r e
  have i : AnalyticAt ℝ t x := analyticAt_id.prod u
  have k : AnalyticAt ℝ (fun p => G (t p)) x := s.comp (f:=t) i
  refine ⟨fun p => (G (t p)).2,analyticAt_snd.comp k,congrArg Prod.snd r,?_,?_⟩
  · filter_upwards [i.continuousAt.eventually (show ∀ᶠ v in 𝓝 (t x), F (G v)=v from e)] with p z
    have m : (G (t p)).1=p := by simpa [F,t] using congrArg Prod.fst z
    have w : (G (t p)).2-R (G (t p))=b p := congrArg Prod.snd z
    have g : (p,(G (t p)).2) = G (t p) := Prod.ext m.symm rfl
    rw [g]
    exact sub_eq_iff_eq_add.mp w
  · filter_upwards [l] with p z
    intro f
    have b₀ : F p=t p.1 := by
      apply Prod.ext
      · simp [F,t]
      · exact sub_eq_iff_eq_add.mpr f
    rw [b₀] at z
    exact congrArg Prod.snd z.symm

end
end Three.ImplicitAnalytic
