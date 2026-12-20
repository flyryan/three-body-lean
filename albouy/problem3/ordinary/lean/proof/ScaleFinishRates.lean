import ScaleFinishPhysical

/-! Typical unconstrained velocities for every ordinary placement and any positive masses. -/
namespace Three.ScaleFinish
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
open ScaleRay ScaleField Sampled ImpulseBridge
variable {m : Data} {q v : Point} {z : State} {n : ℕ} {c : Fin n → ℝ}

/-- Outside one proper algebraic exceptional set for a prescribed degree. -/
theorem bounded (m : Data) (h : Apart q) (a : ∀ i, 0 < c i)
    (o : StrictMono c) (k : ℕ) :
    ImpulseSieve.Abundant fun v => ∀ f : Sampled.Poly n, f.totalDegree ≤ k →
      arc m q v c f :=
  degree (test m q) h a o k

theorem rational (m : Data) (h : Apart q) (a : ∀ i, 0 < c i)
    (o : StrictMono c) (k : ℕ) :
    Dense {v : Point | FreeRank.RationalPoint v ∧ ∀ f : Sampled.Poly n, f.totalDegree ≤ k →
      arc m q v c f} :=
  rational_degree (test m q) h a o k

theorem rates (m : Data) (h : Apart q) (a : ∀ i, 0 < c i) (o : StrictMono c) :
    Typical fun v => ∀ f : Sampled.Poly n, arc m q v c f :=
  every_degree (test m q) h a o

/-- All finite lists in any *prescribed countable collection* at once. -/
theorem together {ι : Type} [Countable ι] (M : ι → Data) (Q : ι → Point)
    (r : ι → ℕ) (C : ∀ i, Fin (r i) → ℝ)
    (h : ∀ i, Apart (Q i)) (a : ∀ i j, 0 < C i j) (o : ∀ i, StrictMono (C i)) :
    Typical fun v => ∀ i, ∀ f : Sampled.Poly (r i), arc (M i) (Q i) v (C i) f :=
  simultaneous M Q r C (fun _ => test _ _) h a o

def once : Fin 1 → ℝ := fun _ => 1

theorem observed (m : Data) (h : Apart q) :
    Typical fun v => ∀ f : Sampled.Poly 1, arc m q v once f :=
  rates m h (fun _ => one_pos) (fun i j e => by have := Subsingleton.elim i j; omega)

end
end Three.ScaleFinish
