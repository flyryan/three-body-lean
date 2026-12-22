import ExitBoundaryFinal

/-! A reciprocal coordinate with weighted ratios is its own inverse. -/
namespace Three.ExitWeights
noncomputable section
open Filter Topology MvPolynomial ExitBoundary
variable {ι : Type} {Y : Option ι → ℝ} {W : ℝ → ℝ → Option ι → ℝ}


def invert (w : ι → ℕ) (Y : Option ι → ℝ) : Option ι → ℝ
  | none => (Y none)⁻¹
  | some i => (Y none)⁻¹ ^ (w i) * Y (some i)

lemma involution (w : ι → ℕ) (u : Y none ≠ 0) :
    invert w (invert w Y) = Y := by
  funext i
  cases i with
  | none => exact inv_inv _
  | some i =>
    simp only [invert, inv_inv, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero (w i) u),
      one_mul]

lemma clear (w : ι → ℕ) (f : MvPolynomial (Option ι) ℝ) :
    ∃ (n : ℕ) (h : MvPolynomial (Option ι) ℝ), ∀ Y : Option ι → ℝ, Y none ≠ 0 →
      eval Y h = Y none ^ n * eval (invert w Y) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, C a, fun Y _ => ?_⟩
    simp
  | add f g a b =>
    obtain ⟨n,p,u⟩ := a
    obtain ⟨m,q,v⟩ := b
    refine ⟨n+m, X none ^ m * p + X none ^ n * q, fun Y k => ?_⟩
    simp only [map_add, map_mul, map_pow, eval_X, u Y k, v Y k, pow_add]
    ring
  | mul_X f i a =>
    obtain ⟨n,p,u⟩ := a
    cases i with
    | none =>
      refine ⟨n+1, p, fun Y k => ?_⟩
      rw [u Y k, map_mul, eval_X, pow_succ]
      simp only [invert]
      field_simp
    | some i =>
      refine ⟨n+w i, p * X (some i), fun Y k => ?_⟩
      rw [map_mul, u Y k, eval_X, map_mul, eval_X, pow_add]
      simp only [invert, inv_pow]
      field_simp

end
end Three.ExitWeights
