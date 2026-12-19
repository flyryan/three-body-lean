module

public import Tilt.Reading

/-! Transport of forces, center of mass, angular momentum and inclination. -/
@[expose] public section
noncomputable section
namespace Tilt.Clock
open Filter Set Topology
open scoped Matrix

variable {C : Clock} {q v : ℝ → Q ℝ} {x y : Q C.FieldAt}
  {L N : V C.FieldAt} {f g : ℝ → V ℝ} {r : ℝ}

theorem Vec.angle (a : C.Vec f L) (b : C.Vec g N)
    (h : ∀ᶠ t in C.atU, Inclined r (f t) (g t)) : Inclined r L N :=
  (((a.dot b).pow 2).eq (((C.reads_real r).mul (a.dot a)).mul (b.dot b))).mpr h

theorem Vec.sum {q : ℝ → Q ℝ} {x : Q C.FieldAt} (a : C.Triple q x) :
    C.Vec (fun t => ∑ i, q t i) (∑ i, x i) := by
  simp only [Fin.sum_univ_three]
  exact ((a 0).add (a 1)).add (a 2)

theorem scalar (C : Clock) (M : System) (i : Idx) :
    C.Reads (fun _ => M.mass i) (M.mass i) := C.reads_real _

namespace Triple

theorem comp_read (a : C.Triple q x) (h : C.Vec f L) :
    C.Vec (fun t => comp (q t) (f t)) (comp x L) := fun i => (a i).dot h

theorem plane_read (a : C.Triple q x) : C.Vec (fun t => plane (q t)) (plane x) :=
  ((a 0).sub (a 2)).cross ((a 1).sub (a 2))

theorem aggregate (a : C.Triple q x) (M : System) :
    C.Vec (fun t => M.aggregate (q t)) (M.aggregate x) :=
  Vec.sum (q:=fun t i => M.mass i • q t i) (x:=fun i => M.mass i • x i)
    (fun i => (a i).scale (C.scalar M i))

theorem center (a : C.Triple q x) (M : System) :
    C.Vec (fun t => M.center (q t)) (M.center x) :=
  (a.aggregate M).scale ((((C.scalar M 0).add (C.scalar M 1)).add (C.scalar M 2)).inv)

theorem centered (a : C.Triple q x) (M : System) :
    C.Triple (fun t => M.centered (q t)) (M.centered x) :=
  fun i => (a i).sub (a.center M)

theorem spin (a : C.Triple q x) (b : C.Triple v y) (M : System) :
    C.Vec (fun t => M.spin (q t) (v t)) (M.spin x y) :=
  aggregate (q:=fun t i => (q t i) ⨯₃ (v t i)) (x:=fun i => x i ⨯₃ y i)
    (fun i => (a i).cross (b i)) M

theorem angular (a : C.Triple q x) (b : C.Triple v y) (M : System) :
    C.Vec (fun t => M.angular (q t) (v t)) (M.angular x y) :=
  (a.centered M).spin (b.centered M) M

theorem force (a : C.Triple q x) (M : System) :
    C.Triple (fun t => M.accel (q t)) (M.accel x) := by
  intro i
  apply Vec.sum (q:=fun t j => (M.mass j * M.interaction (q t) i j) • (q t j - q t i))
    (x:=fun j => (M.mass j * M.interaction x i j) • (x j - x i))
  intro j
  exact ((a j).sub (a i)).scale ((C.scalar M j).mul
    ((C.reads_real M.G).div (((a i).sub (a j)).length.pow 3)))

theorem apart (a : C.Triple q x) (e : Apart (q C.instant)) (cq : ContinuousAt q C.instant) :
    Apart x :=
  fun i j n => (a i).ne (a j) (e i j n) (continuousAt_pi.mp cq i) (continuousAt_pi.mp cq j)

end Triple
end Tilt.Clock
