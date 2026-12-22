import ScaleScalarDecimal

/-! A specific dense family works for every algebraic choice of the constants and the clocks. -/
namespace Three.ScaleScalar
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
open MvPolynomial Sampled ScaleRay ScaleField ImpulseBridge
variable {K : Subfield ℝ} {m : Data} {n : ℕ} {c : Fin n → ℝ}
  {q v : Point} {x : ℝ}

/-- One geometry. Every choice of algebraic positive masses and gravity,
and every finite strictly increasing list of positive algebraic rates. -/
def Universal (q w : Point) :=
  ∀ m : Data, Mass A m → ScaleFinish.Single m q w ∧
    ∀ {n : ℕ} {c : Fin n → ℝ}, (∀ i, IsAlgebraic ℚ (c i)) → (∀ i, 0 < c i) →
      StrictMono c → ∀ f : Sampled.Poly n, arc m q w c f

theorem universal (u : ∀ i, q i ∈ A) (p : ∀ i, v i ∈ A)
    (e : ∀ m : Data, Eligible m (q,v)) (h : 0 < x) (d : Transcendental ℚ x) :
    Universal q (x • v) := by
  intro m b
  refine ⟨trace b (geometry u p) (e m) h (irrational d),?_⟩
  intro n c
  exact exact_clock b u p (e m) h d

theorem dense (a : Apart q) (u : ∀ i, q i ∈ A)
    (h : 0 < x) (d : Transcendental ℚ x) :
    Dense {w : Point | Universal q w ∧ ∃ v, FreeRank.RationalPoint v ∧ w = x • v} := by
  have o : Function.Surjective (fun v : Point => x • v) :=
    fun w => ⟨x⁻¹ • w,smul_inv_smul₀ h.ne' w⟩
  have g := o.denseRange.dense_image (by fun_prop)
    (FreeRank.rational_directions a)
  refine Dense.mono ?_ g
  rintro _ ⟨v,⟨j,k⟩,rfl⟩
  exact ⟨universal u (rational_coords j) k h d,v,j,rfl⟩

theorem named (a : Apart q) (u : ∀ i, q i ∈ A) :
    Dense {w : Point | Universal q w ∧ ∃ v, FreeRank.RationalPoint v ∧ w = factor • v} :=
  dense a u (lt_trans (by norm_num) decimal.1) transcends

end
end Three.ScaleScalar
