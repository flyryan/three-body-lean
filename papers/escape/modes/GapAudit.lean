import GapEscape
import Lean.Util.CollectAxioms

open Three Three.RealPhase Three.GapModes Filter Topology Matrix

-- Check the coefficients directly from the labelled Cartesian gaps.
-- The row-action identity alone would not determine the matrix at a
-- collinear configuration.
example (m : Data) (q : Triple) :
    let x := len (q.b - q.a)
    let y := len (q.c - q.b)
    let z := len (q.c - q.a)
    block m q = m.G •
      !![-((m.m₁+m.m₂)/x^3 + m.m₃/z^3), m.m₃/y^3 - m.m₃/z^3;
         m.m₁/x^3 - m.m₁/z^3, -((m.m₂+m.m₃)/y^3 + m.m₁/z^3)] := by
  dsimp only
  simp only [block, weight, Triple.dist_x, Triple.dist_y, Triple.dist_z,
    div_eq_mul_inv, mul_sub]

-- A tie of two limiting speeds must remain admissible.
example (b : Point) :
    CycleTips.ordinary b ↔
      let x := edgeAt b .x
      let y := edgeAt b .y
      x ×₃ y ≠ 0 ∧ ¬(x ⋆₃ x = y ⋆₃ y ∧ y ⋆₃ y = (x+y) ⋆₃ (x+y)) := by
  unfold CycleTips.ordinary ImpulseSieve.pole ImpulseSieve.speed ImpulseSieve.norm2
  rw [at_z]

variable {m : Data} {I J K : Set ℝ} {p v : ℝ → Triple} {b : Point}
    (c : m.CartesianMotion I p v) (j : ∀ᶠ t in atTop, t ∈ I)
    (a : CycleTips.ordinary b) (l : Tendsto (fun t => t⁻¹ • (p t).pair) atTop (𝓝 b))
    (oj : IsOpen J) (uj : J ⊆ I) (nj : J.Nonempty)

include c j a l oj uj nj

-- Neither a symmetry test nor algebraic independence is an input.
example :
    (∀ s ∈ J, ∀ t ∈ J, block m (p s) * block m (p t) = block m (p t) * block m (p s)) ↔
    ∃ e f : Edge, e ≠ f ∧ ∀ t ∈ I, RealPhase.dist (p t).pair e = RealPhase.dist (p t).pair f :=
  GapModes.classify c j a l oj uj nj

example :
    (∃ x y : Fin 2 → ℝ, x 0 * y 1 ≠ x 1 * y 0 ∧
      ∀ t ∈ J, ∃ r s : ℝ, block m (p t) *ᵥ x = r • x ∧ block m (p t) *ᵥ y = s • y) ↔
    ∃ e f : Edge, e ≠ f ∧ ∀ t ∈ I, RealPhase.dist (p t).pair e = RealPhase.dist (p t).pair f :=
  GapModes.diagonalize c j a l oj uj nj

example (s : ℝ) (i : s ∈ I) :
    (∃ x : Fin 2 → ℝ, x ≠ 0 ∧ ∀ t ∈ J, ∃ r : ℝ, block m (p t) *ᵥ x = r • x) ↔
    ∃ e, IsoCartesian.test m e (p s,v s) :=
  GapModes.launch c j a l i oj uj nj

example (h : CycleOutcome.scalene I p) (q : Triple) :
    (∀ t ∈ J, block m q * block m (p t) = block m (p t) * block m q) ↔
    ∀ e f, RealPhase.dist q.pair e = RealPhase.dist q.pair f :=
  GapModes.compare_iff c j a l h oj uj nj q

example (h : CycleOutcome.scalene I p) (ok : IsOpen K) (uk : K ⊆ I) (nk : K.Nonempty) :
    ∃ s ∈ J, ∃ t ∈ K, 0 < (block m (p s) * block m (p t) -
      block m (p t) * block m (p s)).det := by
  have i := nj.choose_spec
  exact GapModes.witness c j a l (fun e =>
    (CycleOutcome.launch c (uj i)).mp h ((tied_iff c (uj i)).mp e)) oj uj nj ok uk nk

#print axioms Three.GapModes.acceleration
#print axioms Three.GapModes.determinant
#print axioms Three.GapModes.witness
#print axioms Three.GapModes.compare_iff
#print axioms Three.GapModes.classify
#print axioms Three.GapModes.launch
#print axioms Three.GapModes.diagonalize

-- Apply the archive's axiom policy to every new proof module, including
-- private lemmas, not only the public statements above.
open Lean Elab Command in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for mod in [`GapMatrix, `GapWindows, `GapEscape] do
    let some i := env.getModuleIdx? mod | throwError "missing module {mod}"
    for ci in env.header.moduleData[i.toNat]!.constants do
      if ci.isAxiom then throwError "project axiom {ci.name}"
      for a in ← Lean.collectAxioms ci.name do
        unless [`propext, `Classical.choice, `Quot.sound].contains a do
          throwError "unapproved axiom {a} at {ci.name}"
