import ScaleScalarNumbers

/-! Actual low-speed and near-unit launches at both mass lists. -/
namespace Three.ScaleScalar
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
open MvPolynomial Sampled ScaleRay ScaleField ImpulseBridge
variable {K : Subfield ℝ} {m : Data} {n : ℕ} {c : Fin n → ℝ}
  {q v : Point} {x : ℝ}
open ImpulseSpan
/-- These are actual Newtonian launches. The equations of any ordinary arc
through either launch exhaust those of its *own* joint level, including the
stronger assertion with arbitrarily many prescribed algebraic clocks. -/
def Example (m : Data) (q v : Point) :=
  (∃ I Q V, (0:ℝ) ∈ I ∧ (Q 0).pair = q ∧ (V 0).pair = v ∧ m.CartesianMotion I Q V) ∧
  ScaleFinish.Single m q v ∧
  ∀ {n : ℕ} {c : Fin n → ℝ}, (∀ i, IsAlgebraic ℚ (c i)) → (∀ i, 0 < c i) →
    StrictMono c → ∀ f : Sampled.Poly n, arc m q v c f

theorem explicit_pair (h : 0 < x) (d : Transcendental ℚ x) :
    Example first (points 1) (x • speeds) ∧ Example second (points 2) (x • speeds) := by
  have clear (m : Data) (u : ℝ) (a : 6/7 ≤ u) : Apart (points u) := by
    have j := ScaleRay.placement m (FreeRank.clear (ImpulseSpan.eligible m a))
    have k := (m.body (points u)).admissible.mpr j.1
    rwa [body_pair] at k
  obtain ⟨a,b⟩ := both h d
  exact ⟨⟨ScaleFinish.through first (clear first _ (by norm_num)) _,a first mass_first⟩,
    ⟨ScaleFinish.through second (clear second _ (by norm_num)) _,b second mass_second⟩⟩

theorem negative :
    let w := factor • speeds
    Example first (points 1) w ∧ Example second (points 2) w ∧
    first.energy (first.body (points 1)) (first.body w) < -1 ∧
    second.energy (second.body (points 2)) (second.body w) < -3 := by
  have j := explicit_pair (lt_trans (by norm_num) decimal.1) transcends
  exact ⟨j.1,j.2,lt_trans windows.1.2 (by norm_num),lt_trans windows.2.2 (by norm_num)⟩

theorem positive {ε : ℝ} (a : IsAlgebraic ℚ ε) (b : 0 < ε) :
    let s := 1 + ε * factor
    let w := s • speeds
    1 < s ∧ s < 1+ε ∧ Example first (points 1) w ∧ Example second (points 2) w ∧
    13/12 < first.energy (first.body (points 1)) (first.body w) ∧
    93/80 < second.energy (second.body (points 2)) (second.body w) := by
  obtain ⟨i,j,k⟩ := near_one (in_A.mpr a) b
  obtain ⟨u,v⟩ := explicit_pair (zero_lt_one.trans i) k
  exact ⟨i,j,u,v,rising i⟩

end
end Three.ScaleScalar
