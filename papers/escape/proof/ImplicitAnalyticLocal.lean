import EndShiftFinal

/-! A local analytic inverse with both inverse laws on neighborhoods. -/
namespace Three.ImplicitAnalytic
noncomputable section
open Filter Topology
variable {P E Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [CompleteSpace P] in
theorem inverse {f : E → P} {x : E} (a : AnalyticAt ℝ f x)
    (i : E ≃L[ℝ] P) (d : HasFDerivAt f (i : E →L[ℝ] P) x) :
    ∃ g : P → E, AnalyticAt ℝ g (f x) ∧ g (f x)=x ∧
      (∀ᶠ y in 𝓝 (f x), f (g y)=y) ∧ (∀ᶠ u in 𝓝 x, g (f u)=u) := by
  have h : HasStrictFDerivAt f (i : E →L[ℝ] P) x := d.fderiv ▸ a.hasStrictFDerivAt
  let M := h.toOpenPartialHomeomorph f
  have m : x∈M.source := h.mem_toOpenPartialHomeomorph_source
  refine ⟨M.symm,M.analyticAt_symm' m a d.fderiv,M.left_inv m,?_,?_⟩
  · exact (M.open_target.eventually_mem (M.map_source m)).mono fun y k => M.right_inv k
  · exact (M.open_source.eventually_mem m).mono fun u k => M.left_inv k

omit [CompleteSpace E] [CompleteSpace P] in
lemma flat_product {a : P → ℝ} {f : P → E} {x : P}
    (b : AnalyticAt ℝ a x) (c : AnalyticAt ℝ f x)
    (h : a x=0) (k : f x=0) :
    HasFDerivAt (fun y => a y • f y) (0 : P →L[ℝ] E) x := by
  have e := b.differentiableAt.hasFDerivAt.smul c.differentiableAt.hasFDerivAt
  have j : (fderiv ℝ a x).smulRight (0:E)=0 := by ext; simp
  rwa [h,k,zero_smul,j,zero_add] at e

end
end Three.ImplicitAnalytic
