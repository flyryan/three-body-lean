module

public import ThreeBody.FlyJacobi
public import ThreeBody.EscapeSphereMap

/-! # Arbitrarily near-isosceles, scalene, complete Newtonian orbits -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology
namespace ThreeBody.Release.Escape
variable {M : Masses} {E ε : ℝ}

/-- Unit masses, unit gravity, and physical time. No accuracy or initial-value
certificate from an external calculation is required. -/
theorem examples (δ : ℝ) (hδ : 0 < δ) :
    ∃ (e : ℝ) (x u y v : ℝ → ℂ), Jacobi δ e x u y v := by
  obtain ⟨z,H⟩ := Lift.voyages hδ
  exact ⟨_,H.ordinary_vectors⟩

/-- For every prescribed negative energy and angular tolerance, a complete
collision-free three-body motion stays within that tolerance of one fixed
isosceles circle. The triangle is scalene and noncollinear at time zero.
The third body escapes in both time directions. -/
theorem almost_isosceles
    (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁) (hE : E < 0) (hε : 0 < ε) :
    ∃ q w : ℝ → Bodies ℂ, Physical M E ε q w :=
  physical h₂ h₃ hE hε examples

/-- The limiting shape is the same binary point at both ends, never attained.
The initial shape lies off all three isosceles circles. -/
theorem full_lifetime
    (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁) (hE : E < 0) (hε : 0 < ε) :
    ∃ q w : ℝ → Bodies ℂ, Physical M E ε q w ∧
      bodyShape (q 0) ∉ isoscelesSet ∧
      (∀ t, ∃ p ∈ isoscelesSet, InnerProductGeometry.angle (bodyShape (q t)) p < ε) ∧
      (∀ t, bodyShape (q t) ≠ binaryPoint) ∧
      Tendsto (fun t => bodyShape (q t)) atBot (𝓝 binaryPoint) ∧
      Tendsto (fun t => bodyShape (q t)) atTop (𝓝 binaryPoint) := by
  obtain ⟨q,w,H⟩ := almost_isosceles h₂ h₃ hE hε
  exact ⟨q,w,H,H.scalene_start,H.close_to_union,H.avoids_binary,H.shape_limits⟩

/-- No positive angular tolerance forces exact symmetry for all complete
ordinary solutions at the indicated mass, gravity, energy and zero spin. -/
theorem no_forcing
    (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁) (hE : E < 0) :
    ¬ ∃ ε > 0, ∀ q w : ℝ → Bodies ℂ,
      (∀ t, Sundman.ordinary (q t)) →
      (∀ t, HasDerivAt q (w t) t) →
      (∀ t, HasDerivAt w (M.accel (q t)) t) →
      (∀ t, M.center (q t) = 0) → (∀ t, M.center (w t) = 0) →
      (∀ t, M.energyOf (q t) (w t) = E) →
      (∀ t r z, M.angular (q t) (w t) r z = 0) →
      (∀ t, ∃ p ∈ isoscelesSet, InnerProductGeometry.angle (bodyShape (q t)) p < ε) →
      ∀ t, bodyShape (q t) ∈ isoscelesSet := by
  rintro ⟨ε,hε,h⟩
  obtain ⟨q,w,H⟩ := almost_isosceles h₂ h₃ hE hε
  exact H.scalene_start (h q w H.ordinary H.dq H.dw H.center H.drift H.energy
    H.angular H.close_to_union 0)

end ThreeBody.Release.Escape
