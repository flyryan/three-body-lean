module

public import Tilt.Read

/-! Cartesian operations commute with evaluation in the field, including
the Euclidean length, with its specified nonnegative sign. -/
@[expose] public section
noncomputable section
namespace Tilt.Clock
open Filter Set Topology
open scoped Matrix

def Vec (C : Clock) (f : ℝ → V ℝ) (x : V C.FieldAt) := ∀ i, C.Reads (fun t => f t i) (x i)
def Triple (C : Clock) (q : ℝ → Q ℝ) (a : Q C.FieldAt) := ∀ i, C.Vec (fun t => q t i) (a i)

namespace Vec
variable {C : Clock} {f g : ℝ → V ℝ} {x y : V C.FieldAt}

theorem zero (C : Clock) : C.Vec (fun _ => 0) 0 := fun _ => C.reads_zero

theorem add (a : C.Vec f x) (b : C.Vec g y) : C.Vec (fun t => f t+g t) (x+y) :=
  fun i => (a i).add (b i)
theorem sub (a : C.Vec f x) (b : C.Vec g y) : C.Vec (fun t => f t-g t) (x-y) :=
  fun i => (a i).sub (b i)
theorem neg (a : C.Vec f x) : C.Vec (fun t => -(f t)) (-x) :=
  fun i => (a i).neg

theorem scale (a : C.Vec f x) {s : ℝ → ℝ} {u : C.FieldAt} (b : C.Reads s u) :
    C.Vec (fun t => s t • f t) (u • x) := fun i => b.mul (a i)

theorem dot (a : C.Vec f x) (b : C.Vec g y) : C.Reads (fun t => f t ⬝ᵥ g t) (x ⬝ᵥ y) := by
  simp only [Matrix.vec3_dotProduct]
  exact (((a 0).mul (b 0)).add ((a 1).mul (b 1))).add ((a 2).mul (b 2))

theorem cross (a : C.Vec f x) (b : C.Vec g y) : C.Vec (fun t => f t ⨯₃ g t) (x ⨯₃ y) := by
  intro i
  fin_cases i
  · exact ((a 1).mul (b 2)).sub ((a 2).mul (b 1))
  · exact ((a 2).mul (b 0)).sub ((a 0).mul (b 2))
  · exact ((a 0).mul (b 1)).sub ((a 1).mul (b 0))

theorem length (a : C.Vec f x) : C.Reads (fun t => len (f t)) (len x) := by
  have k : 0 ≤ C.raw (fun t => len (f t)) := by
    refine (Germ.coe_le (l:=C.atU) (f:=fun _ => (0:ℝ)) (g:=fun t => len (f t))).mpr ?_
    exact Eventually.of_forall fun t => by change 0 ≤ len (f t); rw [len,root_real]; exact Real.sqrt_nonneg _
  have p : (0 : C.Base) ≤ ↑(len x) := by
    change (0 : C.FieldAt) ≤ len x
    by_cases e : x = 0
    · simp [e,len,root]
    exact (len_pos e).le
  apply (sq_eq_sq₀ k p).mp
  change C.raw (fun t => len (f t)^2) = ↑(len x ^ 2)
  simp only [len_sq]
  exact a.dot a

theorem eq_at (a : C.Vec f x) (b : C.Vec g y) (e : x=y)
    (cf : ContinuousAt f C.instant) (cg : ContinuousAt g C.instant) :
    f C.instant = g C.instant :=
  funext fun i => (a i).eq_at (b i) (congrFun e i)
    (continuousAt_pi.mp cf i) (continuousAt_pi.mp cg i)

theorem ne (a : C.Vec f x) (b : C.Vec g y) (e : f C.instant ≠ g C.instant)
    (cf : ContinuousAt f C.instant) (cg : ContinuousAt g C.instant) : x ≠ y :=
  fun h => e (a.eq_at b h cf cg)

theorem move_read (a : C.Vec f x) (b : C.Vec g y) (s : Bool) :
    C.Vec (fun t => move (f t) s (g t)) (move x s y) := by
  have two : C.Reads (fun _ => 2) 2 := by
    simpa only [map_ofNat] using C.reads_real 2
  have u : C.Vec (fun t => mirror (f t) (g t)) (mirror x y) :=
    b.sub (a.scale ((two.mul (b.dot a)).div (a.dot a)))
  cases s
  · exact u.neg
  · exact u

end Vec
end Tilt.Clock
