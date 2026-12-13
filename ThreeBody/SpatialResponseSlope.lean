module

public import ThreeBody.SpatialNominalFit

/-! # An exact Lipschitz bound for all fourteen prediction polynomials -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Family
open Enclosures.TestFlight (problem)
variable {M : Masses} {Q V X Y : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {a r : ℝ} {ε δ : ℚ}

open Seven

/-- Sum of the absolute tail coefficients weighted by their degrees. -/
def slope : List ℤ → ℤ
  | [] => 0
  | c :: l => Seven.mass (c :: l) + slope l

lemma variation {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (l : List ℤ) :
    |x * evalTail x l - y * evalTail y l| ≤ |x-y| * (slope l : ℝ) := by
  induction l with
  | nil => simp [evalTail,slope]
  | cons c l ih =>
    have hs := tail_bound hx (c :: l)
    have eq : x * evalTail x (c :: l) - y * evalTail y (c :: l) =
        (x-y)*evalTail x (c :: l) + y*(x*evalTail x l - y*evalTail y l) := by
      rw [evalTail,evalTail]
      ring
    rw [eq,slope,Int.cast_add,mul_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hy).trans ih

def safeSlope (o : Output) := 12 * slope o.tail ≤ (o.radius:ℤ)*2^85

instance (o : Output) : Decidable (safeSlope o) := by unfold safeSlope; infer_instance

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem table_slopes : ∀ i : Fin 7, safeSlope (data i).time ∧ safeSlope (data i).distance := by
  decide +kernel

end Newton.Family

end ThreeBody.Space
