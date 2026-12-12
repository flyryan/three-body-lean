module

public import ThreeBody.Sundman

/-! # Starting velocities for the scalene launch example -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Scalene

abbrev Plane := EuclideanSpace ℝ (Fin 2)
def xy (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]
def masses : Masses :=
  ⟨1,101/100,51/50,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
def initial : Bodies Plane := (xy 0 0,xy 1 0,xy (49/100) (1/20))

theorem placement : triangle initial := by
  simp only [triangle,Variational.independent,leftGap,rightGap,initial,xy,
    ← real_inner_self_eq_norm_sq,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_succ]
  norm_num

/-- Among paths with no earlier alignment. No assertion here about the
number of other solutions once earlier alignments are permitted. -/
theorem direct :
    ∃! z : ℝ × Bodies Plane, Collapse masses initial 0 z.1 z.2 ∧
      masses.energyOf initial z.2 = 1 :=
  physical_energy masses placement 0 zero_le_one

/-- The three rounded displays, taken literally as exact rational inputs.
The original unrounded velocities are different inputs. -/
def digits (a b c d e f : ℝ) : Bodies Plane :=
  (xy (a/1000000) (b/1000000),xy (c/1000000) (d/1000000),
    xy (e/1000000) (f/1000000))

def first := digits 2414981 (-188335) (-2467809) (-171635) 75986 354594
def second := digits 2389388 268599 (-2446323) 263412 79802 (-524162)
def third := digits 2432320 (-26756) (-2488950) (-17539) 79921 43598
def spin (V : Bodies Plane) :=
  masses.angular initial V (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)

theorem spins : spin first = -247577/757500000000 ∧ spin second = 54033/505000000000 ∧
    spin third = 100229/757500000000 := by
  norm_num [spin, Masses.angular, Masses.relative, Masses.total, components, masses,
    initial, first, second, third, digits, xy, EuclideanSpace.inner_single_right, Real.inner_apply]

theorem rounded :
    ¬Sundman.EventuallyCollides masses initial first ∧
    ¬Sundman.EventuallyCollides masses initial second ∧
    ¬Sundman.EventuallyCollides masses initial third := by
  have hh (V : Bodies Plane) (h : spin V ≠ 0) :
      ¬Sundman.EventuallyCollides masses initial V := Sundman.exclude_spin h
  exact ⟨hh _ (by rw [spins.1]; norm_num),hh _ (by rw [spins.2.1]; norm_num),
    hh _ (by rw [spins.2.2]; norm_num)⟩

end Scalene

end ThreeBody
