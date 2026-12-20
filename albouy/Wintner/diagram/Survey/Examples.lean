module

public import Survey.Boundary
public import Compass.Cases

@[expose] public section
namespace Survey
open Compass Set Filter Topology Tilt Four Horizon
open scoped Matrix
variable {α : Type} {m : Label → ℝ} {u : Row Label ℝ} {G : ℝ}
  {i j k l : Label} {A : Input} {D : Table ℝ}

open Input Verdict

/-- Even an arbitrarily small nonzero change of the last mass rules
out a moving plane for this equally spaced set of velocities. -/
theorem change_last (g : 0<G) {δ : ℚ} (h : -126<δ) (z : δ≠0) :
    ¬Possible G (Progression.row 63 148 107 (126+δ)) := by
  have j:=outcome_ok g (Progression.row 63 148 107 (126+δ))
  simp only [Progression.near δ h,z,ite_false] at j
  exact j.2

set_option maxHeartbeats 6000000 in
/-- The missing case is genuine even for integer data, since the
four velocities may be central without any permutation symmetry. -/
theorem exact_gap : outcome (build 63 148 107 126 1 4 9 1 4 1)=centralGap := by
  decide +kernel

set_option maxHeartbeats 6000000 in
/-- Examples include a square, repeated collinear points, a regular
tetrahedron and a zero mass. Only the first two rows are positive answers. -/
theorem results :
    outcome (build 1 1 1 1  1 2 1 1 2 1)=yes ∧
    outcome (build 1 2 3 3  0 5 5 5 5 4)=yes ∧
    outcome (build 1 1 3 4  0 5 5 5 5 4)=no ∧
    outcome (build 1 1 3 4  0 1 4 1 4 1)=repeatedLine ∧
    outcome (build 1 1 1 1  1 1 1 1 1 1)=noFlatDiagram ∧
    outcome (build 1 1 3 0  0 5 5 5 5 4)=badMass := by
  decide +kernel

end Survey
