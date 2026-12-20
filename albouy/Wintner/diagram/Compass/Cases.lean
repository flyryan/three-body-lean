module

public import Compass.Criterion

@[expose] public section
namespace Compass
open Set Filter Topology Tilt Four Horizon
open scoped Matrix
variable {i j k l : Label} {m : Label → ℝ} {u b : Row Label ℝ}
  {x y z d n : V ℝ} {q v : ℝ → Row Label ℝ} {I : Set ℝ}
  {σ : Equiv.Perm Label} {r t G : ℝ}
namespace Input

set_option maxHeartbeats 4000000 in
/-- Every row lists four masses, then six squared relative speeds in
lexicographic order: AB, AC, AD, BC, BD, CD. -/
theorem examples :
    (build 3 3 1 2  4 5 10 5 10 25).test=true ∧
    (build 4 3 1 2  4 5 10 5 10 25).test=false ∧
    (build 1 1 3 3  4 5 13 13 5 16).test=true ∧
    (build 1 1 3 3  4 1 9 9 1 16).test=true ∧
    (build 1 2 3 3  0 5 5 5 5 4).test=true ∧
    (build 1 1 3 4  0 5 5 5 5 4).test=false ∧
    (build 1 1 1 1  1 1 1 1 1 1).test=false ∧
    (build 1 1 3 4  9 1 1 1 1 0).test=false := by
  decide +kernel

end Input

end Compass
