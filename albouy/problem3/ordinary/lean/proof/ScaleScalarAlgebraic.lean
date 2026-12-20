import ScaleScalarOrbit
import Mathlib.FieldTheory.AlgebraicClosure

/-! Algebraic geometries and rates permit every positive transcendental velocity factor. -/
namespace Three.ScaleScalar
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
open MvPolynomial Sampled ScaleRay ScaleField ImpulseBridge
variable {K : Subfield ℝ} {m : Data} {n : ℕ} {c : Fin n → ℝ}
  {q v : Point} {x : ℝ}

/-- Real algebraic numbers. -/
abbrev A := (algebraicClosure ℚ ℝ).toSubfield

theorem in_A {y : ℝ} : y ∈ A ↔ IsAlgebraic ℚ y :=
  mem_algebraicClosure_iff

theorem rat (r : ℚ) : (r:ℝ) ∈ A :=
  in_A.mpr (isAlgebraic_ratCast ℚ r)

theorem irrational (d : Transcendental ℚ x) : Transcendental A x :=
  d.algebraicClosure

theorem length_alg (b : ∀ i, q i ∈ A) (e : Edge) :
    RealPhase.dist q e ∈ A := by
  have g (i) : edgeAt q e i ∈ A := by
    cases e
    · rw [at_x];exact b _
    · rw [at_y];exact b _
    · rw [at_z,Pi.add_apply,at_x,at_y]
      exact add_mem (b _) (b _)
  apply in_A.mpr
  refine IsAlgebraic.of_pow (show 0 < (2:ℕ) by decide) ?_
  rw [RealPhase.dist,Real.sq_sqrt (show 0 ≤ edgeAt q e ⋆₃ edgeAt q e from
    add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _))]
  exact in_A.mp (add_mem (add_mem (mul_mem (g 0) (g 0)) (mul_mem (g 1) (g 1))) (mul_mem (g 2) (g 2)))

theorem geometry (b : ∀ i, q i ∈ A) (j : ∀ i, v i ∈ A) : Geometry A q v :=
  ⟨b,j,length_alg b⟩

theorem rational_coords (h : FreeRank.RationalPoint q) : ∀ i, q i ∈ A := by
  obtain ⟨w,g⟩ := h
  intro i
  rw [←g i]
  exact rat _

/-- Arbitrary real polynomial coefficients, all positive algebraic rates. -/
theorem exact_clock (b : Mass A m) (j : ∀ i, q i ∈ A) (k : ∀ i, v i ∈ A)
    (e : Eligible m (q,v)) (h : 0 < x) (d : Transcendental ℚ x)
    (a : ∀ i, IsAlgebraic ℚ (c i)) (r : ∀ i, 0 < c i) (o : StrictMono c)
    (p : Sampled.Poly n) : arc m q (x • v) c p :=
  independent b (geometry j k) e h (irrational d) (fun i => in_A.mpr (a i)) r o p

end
end Three.ScaleScalar
