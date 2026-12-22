import ScaleFieldMany

/-! All degrees on almost every velocity at an arbitrary separated placement. -/
namespace Three.ScaleField
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
open ScaleRay Sampled ImpulseBridge
variable {m : Data} {q v : Point} {n : ℕ} {c : Fin n → ℝ}

theorem rational_degree (h : LargeRows m q) (hq : Apart q) (a : ∀ i, 0 < c i)
    (o : StrictMono c) (k : ℕ) :
    Dense {v : Point | FreeRank.RationalPoint v ∧ ∀ f : Sampled.Poly n, f.totalDegree ≤ k →
      arc m q v c f} :=
  FreeRank.plentiful (degree h hq a o k)

theorem every_degree (h : LargeRows m q) (hq : Apart q) (a : ∀ i, 0 < c i)
    (o : StrictMono c) :
    Typical (fun v => ∀ f : Sampled.Poly n, arc m q v c f) :=
  (many (degree h hq a o)).mono (fun _ d f => d f.totalDegree f le_rfl)

/-- The same relative velocity works for countably many tests. Each test fixes a
placement, masses, gravitational constant and finitely many ordered clocks.
The observation polynomial may have arbitrary real coefficients. -/
theorem simultaneous {ι : Type} [Countable ι] (M : ι → Data) (Q : ι → Point)
    (r : ι → ℕ) (C : ∀ i, Fin (r i) → ℝ)
    (h : ∀ i, LargeRows (M i) (Q i)) (hq : ∀ i, Apart (Q i))
    (a : ∀ i j, 0 < C i j) (o : ∀ i, StrictMono (C i)) :
    Typical fun v => ∀ i, ∀ f : Sampled.Poly (r i), arc (M i) (Q i) v (C i) f :=
  multiple (fun i => every_degree (h i) (hq i) (a i) (o i))

end
end Three.ScaleField
