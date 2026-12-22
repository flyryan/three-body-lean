import ExitWeightsInversion

/-! Recover all degrees of independence in the original variables. -/
namespace Three.ExitWeights
noncomputable section
open Filter Topology MvPolynomial ExitBoundary
variable {ι : Type} {Y : Option ι → ℝ} {W : ℝ → ℝ → Option ι → ℝ}


lemma zero (f : MvPolynomial (Option ι) ℝ)
    (h : ∀ Y : Option ι → ℝ, Y none ≠ 0 → eval Y f = 0) :
    f = 0 := by
  have e : X none * f = 0 := by
    apply MvPolynomial.funext
    intro Y
    rw [map_mul, eval_X, map_zero]
    by_cases n : Y none = 0
    · rw [n, zero_mul]
    rw [h Y n, mul_zero]
  exact (mul_eq_zero.mp e).resolve_left (X_ne_zero _)

theorem descend (w : ι → ℕ)
    (a : ∀ᶠ s in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ), W s t none ≠ 0)
    (b : full (fun s t => invert w (W s t))) :
    full W := by
  intro f e
  obtain ⟨n,p,r⟩ := clear w f
  have hp : p=0 := by
    apply b
    filter_upwards [e,a] with s j l
    filter_upwards [j,l] with t k u
    rw [r _ (show invert w (W s t) none ≠ 0 from inv_ne_zero u), involution w u, k, mul_zero]
  apply zero
  intro Y u
  have m : invert w Y none ≠ 0 := inv_ne_zero u
  have x:=r (invert w Y) m
  rw [hp, map_zero, involution w u] at x
  exact (mul_eq_zero.mp x.symm).resolve_left (pow_ne_zero _ m)

end
end Three.ExitWeights
