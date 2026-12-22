import GapMatrix
import TraceLocus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! On any open subinterval, algebraic independence of the three distances
forces the two gap contrasts to span the plane. The two observation windows
need not meet. -/
namespace Three.GapModes
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Trace MvPolynomial

variable {m : Data} {I J K : Set ℝ} {p v : ℝ → Triple}

/-- Clearing the three cubed distances in a linear contrast test. -/
private def testPoly (a b : ℝ) : SidePoly :=
  C a * X .y ^ 3 * (X .z ^ 3 - X .x ^ 3) +
  C b * X .x ^ 3 * (X .z ^ 3 - X .y ^ 3)

private lemma clear {q : Triple} (h : q.apart) {a b : ℝ}
    (e : a * (weight q .x - weight q .z) + b * (weight q .y - weight q .z) = 0) :
    eval (RealPhase.dist q.pair) (testPoly a b) = 0 := by
  have x := (q.admissible.mpr h) .x
  have y := (q.admissible.mpr h) .y
  have z := (q.admissible.mpr h) .z
  simp only [testPoly, map_add, map_sub, map_mul, map_pow, eval_C, eval_X]
  unfold weight at e
  field_simp at e
  linear_combination e

private lemma coefficients {a b : ℝ} (h : testPoly a b = 0) : a = 0 ∧ b = 0 := by
  -- Formal evaluations only. No colliding configurations are used.
  constructor
  · simpa [testPoly] using congrArg (eval (fun i => if i = Edge.x then (0:ℝ) else 1)) h
  · simpa [testPoly] using congrArg (eval (fun i => if i = Edge.y then (0:ℝ) else 1)) h

/-- A side polynomial on an open window is a side polynomial on the full arc. -/
lemma extend (c : m.CartesianMotion I p v) (o : IsOpen J) (u : J ⊆ I)
    (n : J.Nonempty) {f : SidePoly}
    (h : ∀ t ∈ J, eval (RealPhase.dist (p t).pair) f = 0) :
    ∀ t ∈ I, eval (RealPhase.dist (p t).pair) f = 0 := by
  obtain ⟨s, hs⟩ := n
  obtain ⟨l, r, hs', sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (o.mem_nhds hs)
  have le := sub.trans u
  have cm : m.CartesianMotion (Set.Ioo l r) p v :=
    ⟨isOpen_Ioo, isPreconnected_Ioo, fun t k => c.apart t (le k),
     fun t k => c.center t (le k), fun t k => c.velocity t (le k),
     fun t k => c.first t (le k), fun t k => c.second t (le k)⟩
  have z : sideMap f ∈ equationsOf (arc I p v) := by
    rw [exact_ideal c (u hs), ← exact_ideal cm hs']
    apply on_arc.mpr
    intro t k
    rw [read_sides (Trace.valid cm _ (holds k))]
    exact h t (sub k)
  intro t i
  rw [← read_sides (Trace.valid c _ (holds i))]
  exact on_arc.mp z t i

def freeSides (I : Set ℝ) (p : ℝ → Triple) :=
  ∀ f : SidePoly, (∀ t ∈ I, eval (RealPhase.dist (p t).pair) f = 0) → f = 0

lemma span (c : m.CartesianMotion I p v) (d : freeSides I p)
    (o : IsOpen J) (u : J ⊆ I) (n : J.Nonempty) {a b : ℝ}
    (h : ∀ t ∈ J, a * (weight (p t) .x - weight (p t) .z) +
      b * (weight (p t) .y - weight (p t) .z) = 0) : a = 0 ∧ b = 0 :=
  coefficients (d _ (extend c o u n (fun t i => clear (c.apart t (u i)) (h t i))))

/-- The comparison configuration need not occur on this orbit. -/
theorem reference (c : m.CartesianMotion I p v) (d : freeSides I p)
    (o : IsOpen J) (u : J ⊆ I) (n : J.Nonempty) (q : Triple) :
    (∀ t ∈ J, Commute (block m q) (block m (p t))) ↔
      ∀ e f, RealPhase.dist q.pair e = RealPhase.dist q.pair f := by
  constructor
  · intro h
    have z := span c d o u n (a := -(weight q .y - weight q .z))
      (b := weight q .x - weight q .z) (fun t i => by
        rw [neg_mul, add_comm, ← sub_eq_add_neg]
        exact (commute_iff _ _ _).mp (h t i))
    have same (e : Edge) : weight q e = weight q .z := by
      cases e
      · exact sub_eq_zero.mp z.2
      · exact sub_eq_zero.mp (neg_eq_zero.mp z.1)
      · rfl
    intro e f
    exact (show Odd 3 by decide).pow_injective
      (inv_injective ((same e).trans (same f).symm))
  intro h t _
  rw [commute_iff, wedge]
  simp only [weight, h .x .z, h .y .z, sub_self, zero_mul]

theorem windows (c : m.CartesianMotion I p v) (d : freeSides I p)
    (oj : IsOpen J) (uj : J ⊆ I) (nj : J.Nonempty)
    (ok : IsOpen K) (uk : K ⊆ I) (nk : K.Nonempty) :
    ∃ s ∈ J, ∃ t ∈ K, 0 < (bracket m (p s) (p t)).det := by
  by_contra bad
  have z (s) (i : s ∈ J) := (reference c d ok uk nk (p s)).mp (fun t j => by
    apply (commute_iff _ _ _).mpr
    by_contra ne
    exact bad ⟨s,i,t,j,(positive_iff _ _ _).mpr ne⟩)
  exact one_ne_zero (span c d oj uj nj (a := 1) (b := 0)
    (fun s i => by simp [weight, z s i .x .z])).1

end
end Three.GapModes
