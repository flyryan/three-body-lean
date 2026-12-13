module

public import ThreeBody.SpaceAnalyticComplex
public import ThreeBody.SpaceAnalyticGlue

/-! # Uniform analytic continuation for all bounded orbits of the 26-coordinate field -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

/-- A single positive width for a given mass and energy choice, without
restriction on the real center, number of binary encounters or orbit. -/
theorem sphere_strip (M : Masses) (e : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v : ℝ → Sphere,
      (∀ t, HasDerivAt v (sphereField M e (v t)) t) → (∀ t, ‖v t‖ ≤ 1) →
      ∃ V : ℂ → ComplexState, DifferentiableOn ℂ V {w | |w.im| < ε} ∧
        (∀ t : ℝ, V (t : ℂ) = encode (v t)) ∧ (∀ w : ℂ, |w.im| < ε → ‖V w‖ ≤ 2) := by
  obtain ⟨G, hG, hg⟩ := sphere_complex M e
  obtain ⟨r,hr,H⟩ := holomorphic_strip hG
  refine ⟨r,hr,?_⟩
  intro v dv bv
  refine H (fun t => encode (v t)) ?_ (fun t => (encode_norm _).trans (bv t))
  intro t
  rw [hg]
  exact encode.hasFDerivAt.comp_hasDerivAt t (dv t)

end ThreeBody.Space
