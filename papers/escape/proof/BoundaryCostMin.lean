import CycleOutcomeFinal

/-! Any limit of exact penalty minima minimizes the residual weight. -/
namespace Three.BoundaryCost
noncomputable section
open MvPolynomial Filter Topology Set SampleCritical SampleSwap SamplePoint 
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]


lemma limit_min (φ : R →+* ℝ) (f : MvPolynomial ι R) (d : ℕ)
    (u : ι → ℝ) (e : eval₂Hom φ u f = 0)
    {x : ℕ → ι → ℝ} {a : ι → ℝ} {L : ℕ → ℝ}
    (k : ∀ n, 0≤L n)
    (h : ∀ n,cost φ f d (L n) (x n) ≤ cost φ f d (L n) u)
    (l : Tendsto x atTop (𝓝 a)) : weight d a ≤ weight d u := by
  have b : Continuous (weight (ι:=ι) d) := by
    unfold weight
    fun_prop
  apply le_of_tendsto ((b.tendsto _).comp l)
  apply Eventually.of_forall
  intro n
  have v := h n
  rw [cost,cost,e,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_add] at v
  exact (le_add_of_nonneg_left (mul_nonneg (mul_nonneg (by positivity) (k n))
    (sq_nonneg _))).trans v

end
end Three.BoundaryCost
