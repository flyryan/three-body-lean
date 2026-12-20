import ImplicitAnalyticPaths

/-! Analytic and pointwise inversion on continuous functions with no zero. -/
namespace Three.ImplicitAnalytic
noncomputable section
open Filter Topology
variable {X : Type} [TopologicalSpace X] [CompactSpace X]

theorem reciprocal {p : C(X,ℝ)} (e : ∀ t, p t≠0) :
    AnalyticAt ℝ Ring.inverse p := by
  obtain ⟨z,rfl⟩ := (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr e
  exact analyticAt_inverse z

omit [CompactSpace X] in
theorem value {p : C(X,ℝ)} (e : ∀ t, p t≠0) (x : X) :
    Ring.inverse p x = (p x)⁻¹ := by
  have u := (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr e
  have k : p x * Ring.inverse p x = 1 :=
    congrArg (fun f : C(X,ℝ) => f x) (Ring.mul_inverse_cancel p u)
  exact (mul_left_cancel₀ (e x)) (k.trans (mul_inv_cancel₀ (e x)).symm)

theorem inverse_sqrt {p : C(X,ℝ)} (e : ∀ t, 0<p t) :
    AnalyticAt ℝ (fun y => Ring.inverse (sq y)) p ∧
      ∀ t, Ring.inverse (sq p) t=(Real.sqrt (p t))⁻¹ := by
  have z : ∀ t, sq p t≠0 := fun t => (Real.sqrt_pos.mpr (e t)).ne'
  exact ⟨(reciprocal z).comp (sqrt e),value z⟩

end
end Three.ImplicitAnalytic
