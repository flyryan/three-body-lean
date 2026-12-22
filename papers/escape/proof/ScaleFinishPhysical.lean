import ScaleFieldFinal
import WeakRankFinal

/-! Unconditional consequences of the geometric test on relative launches. -/
namespace Three.ScaleFinish
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
open ScaleRay ScaleField Sampled ImpulseBridge
variable {m : Data} {q v : Point} {z : State} {n : ℕ} {c : Fin n → ℝ}

theorem test (m : Data) (q : Point) : LargeRows m q :=
  fun _ a => WeakRank.family a

/-- Non-vacuity for every ordinary position and velocity. -/
theorem through (m : Data) (h : Apart q) (v : Point) :
    ∃ I Q V, (0:ℝ) ∈ I ∧ (Q 0).pair = q ∧ (V 0).pair = v ∧ m.CartesianMotion I Q V := by
  have g : m.Valid (m.body q,m.body v) :=
    ⟨(m.body q).admissible.mp (by rwa [m.body_pair]),m.body_centered _,m.body_centered _⟩
  obtain ⟨I,Q,V,t,b,d,u⟩ := m.local_existence g
  exact ⟨I,Q,V,t,by rw [b,m.body_pair],by rw [d,m.body_pair],u⟩

theorem scales (R : Path) (g : Eligible m z)
    (a : ∀ i, 0 < c i) (o : StrictMono c) :
    ∃ bad : Set ℝ, bad.Countable ∧ ∀ x : ℝ, 0 < x → x ∉ bad →
      ∀ f : Sampled.Poly n, R.Observes m (m.restore z) c x f :=
  ScaleRay.all_scales R (FreeRank.clear g) (WeakRank.family g) a o

theorem finite (R : Path) (g : Eligible m z)
    (a : ∀ i, 0 < c i) (o : StrictMono c) (k : ℕ) :
    {x : ℝ | 0 < x ∧ ∃ f : Sampled.Poly n, f.totalDegree ≤ k ∧
      ¬R.Observes m (m.restore z) c x f}.Finite :=
  ScaleRay.fixed_degree R (FreeRank.clear g) (WeakRank.family g) a o k

end
end Three.ScaleFinish
