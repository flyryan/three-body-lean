import ScaleFieldColumns
import FreeRankFinal

/-! Real linear combinations, from large speeds to generic velocities at the given position. -/
namespace Three.ScaleField
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
open ScaleRay Sampled ImpulseBridge
variable {ι : Type} [Fintype ι] {m : Data} {q : Point} {n : ℕ} {c : Fin n → ℝ}

/-- The weak-coupling rank test is the only physical input. -/
def LargeRows (m : Data) (q : Point) :=
  ∀ v : Point, Eligible m (q,v) → Small m (q,v)

def shellAt (m : Data) (z : State) :=
  m.shell (m.energy (m.body z.1) (m.body z.2)) (m.angular (m.body z.1) (m.body z.2))

theorem at_one (m : Data) (z : State) :
    Path.speed.launch (m.restore z) 1 = m.restore z := by
  rcases z with ⟨q,v⟩
  rw [base,one_smul]

theorem list (h : LargeRows m q) (hq : Apart q) (a : ∀ i, 0 < c i)
    (o : StrictMono c) (f : ι → Sampled.Poly n) :
    ∀ᶠ v in RealPhase.generic, ∀ u : ι → ℝ, holds m c (linear f u) (m.restore (q,v)) →
      Clocks.allValues (shellAt m (q,v)) (linear f u) := by
  have M := lifts (columns m hq c f)
  filter_upwards [M,ImpulseSieve.freely_moving q hq] with w l V
  have J : Eligible m (q,w) := V.eligible m
  have C := FreeRank.clear J
  have b := placement m C
  have n := moving m C
  have A := large Path.speed C (h w J) a o
  intro u j
  have r : holds m c (linear f u) (Path.speed.launch (m.restore (q,w)) 1) :=
    by rw [at_one]; exact j
  obtain ⟨d,g,v,k,mv,vs⟩ := l u ((holds_linear
    (Path.speed.valid b one_pos) c f u).mp r)
  have F : ∀ᶠ x in atTop, Clocks.allValues
      (Path.speed.level (m.restore (q,w)) x m) (linear f (v x)) := by
    filter_upwards [A,eventually_gt_atTop (0 : ℝ)] with x i j
    exact i _ ((holds_linear (Path.speed.valid b j) c f (v x)).mpr (mv x j))
  have p := Path.fiber n k F one_pos
  rw [Path.level,at_one] at p
  intro t y e
  have z := p t y e
  rw [linear_eval,vs,dotProduct_smul,smul_eq_mul] at z
  rw [linear_eval]
  exact (mul_eq_zero.mp z).resolve_left g

end
end Three.ScaleField
