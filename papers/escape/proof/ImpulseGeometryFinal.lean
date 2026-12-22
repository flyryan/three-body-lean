import ImpulseGeometrySmooth

/-! Injectivity of the differentials of the shifts, heights and weights. -/
namespace Three.ImpulseGeometry
noncomputable section
open RealPhase Filter Topology
variable {q v w u a b : V ℝ} {x y : Point} {α β γ : ℝ}
variable {p : State} {i : Fin 8 → ℝ} {A : Point → Point} {e : Edge} {c : Edge → ℝ}

lemma direction {f : State → ℝ} {q : State} (d : DifferentiableAt ℝ f p)
    (b : fderiv ℝ f p q = 0) :
    HasDerivAt (fun t : ℝ => f (p + t • q)) 0 0 := by
  have z : HasDerivAt (fun t : ℝ => p + t • q) q 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const q).const_add p
  have j : HasFDerivAt f (fderiv ℝ f p) (p + (0:ℝ) • q) := by simpa using d.hasFDerivAt
  have t := HasFDerivAt.comp_hasDerivAt (f:=fun t : ℝ => p + t • q) 0 j z
  rw [b] at t
  exact t

/-- The three weights and six quadratic shape parameters distinguish all
eight tangent directions of the displayed linear slice. -/
theorem injection (h : edgeAt p.2 .x ×₃ edgeAt p.2 .y ≠ 0)
    (k : ∀ e, 0 < height A e p) (w : ∀ e, c e ≠ 0)
    (a : DifferentiableAt ℝ A p.2)
    (sw : ∀ e, fderiv ℝ (weight c e) p (slice p.2 i) = 0)
    (sd : ∀ e, fderiv ℝ (shift A e) p (slice p.2 i) = 0)
    (sh : ∀ e, fderiv ℝ (height A e) p (slice p.2 i) = 0) :
    i=0 := by
  have m (e) := smooth a (velocity_edges h e) (k e) c
  exact kernel h k w (fun e => direction (m e).1 (sw e))
    (fun e => direction (m e).2.1 (sd e)) (fun e => direction (m e).2.2 (sh e))

end
end Three.ImpulseGeometry
