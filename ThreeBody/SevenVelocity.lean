module

public import ThreeBody.Sundman

/-! # The exact launch family in the seven-pass experiment -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Seven

abbrev Space := EuclideanSpace ℝ (Fin 3)
def vector (x y z : ℝ) : Space := WithLp.toLp 2 ![x, y, z]

def masses : Masses := ⟨3,4,5,1,by norm_num,by norm_num,by norm_num,by norm_num⟩

def initial : Bodies Space :=
  (vector 1 3 0, vector (-2) (-1) 0, vector 1 (-1) 0)

def velocities (r : ℝ) : Bodies Space :=
  (vector (r/1000000) 0 (r/1000),
    vector (-3*r/4000000) 0 (-2*r/1000), vector 0 0 (r/1000))

/-- The angular momentum component in the yz plane, computed directly
from the positions, masses and velocities, with no trajectory input. -/
theorem spin_value (r : ℝ) :
    masses.angular initial (velocities r) (EuclideanSpace.single 1 1)
      (EuclideanSpace.single 2 1) = 3*r/250 := by
  norm_num [Masses.angular, Masses.relative, Masses.total, components, masses, initial,
    velocities, vector, EuclideanSpace.inner_single_right, Real.inner_apply]
  ring

/-- This excludes total collision at any positive time in the specified
class. No restriction on the sign or magnitude of the nonzero multiplier. -/
theorem exclude (r : ℝ) (hr : r ≠ 0) :
    ¬ Sundman.EventuallyCollides masses initial (velocities r) := by
  apply Sundman.exclude_spin (u := EuclideanSpace.single 1 1) (z := EuclideanSpace.single 2 1)
  rw [spin_value]
  exact div_ne_zero (mul_ne_zero (by norm_num) hr) (by norm_num)

end Seven

end ThreeBody
