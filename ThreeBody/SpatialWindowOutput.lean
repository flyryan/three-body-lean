module

public import ThreeBody.SpaceSharedFull

/-! # Short fractions with a reserved allowance for rounding -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Horizon.Shared
open Enclosures

def roundedVector (k : ℕ) (p : Search.Point) : Search.Point :=
  fun i => chop k (p i)

def compact (k : ℕ) (y : Search.Positions) : Search.Positions :=
  (roundedVector k y.1, roundedVector k y.2.1, roundedVector k y.2.2)

lemma vector_bound (k : ℕ) (p : Search.Point) :
    ‖Search.point p - Search.point (roundedVector k p)‖ ≤ 2*(1/2:ℝ)^k := by
  let v := Search.point p - Search.point (roundedVector k p)
  have h (i : Fin 3) : (v i)^2 ≤ ((1/2:ℝ)^k)^2 :=
    sq_le_sq.mpr ((chop_error k (p i)).trans (le_abs_self _))
  apply (sq_le_sq₀ (norm_nonneg v) (by positivity)).mp
  rw [norm3]
  change (v 0)^2 + (v 1)^2 + (v 2)^2 ≤ _
  nlinarith [h 0,h 1,h 2]

lemma compact_bound (k : ℕ) (y : Search.Positions) :
    ‖Search.realize y - Search.realize (compact k y)‖ ≤ 2*(1/2:ℝ)^k := by
  rw [Prod.norm_def,Prod.norm_def]
  exact max_le (vector_bound k y.1) (max_le (vector_bound k y.2.1) (vector_bound k y.2.2))

/-- Keep at least 64 extra binary places so a separate calculation can
also test the positions at substantially finer accuracy. -/
def outputBits (ε : ℚ) := driftBits ε + 64

theorem compact_error {ε : ℚ} (he : 0 < ε) (y : Search.Positions) :
    ‖Search.realize y - Search.realize (compact (outputBits ε) y)‖ < (ε:ℝ)/2 := by
  have h : 4*Search.noise (driftBits ε) < ε := by
    rw [driftBits,dite_eq_left he]
    exact Nat.find_spec (precision_exists he)
  have hr : (4:ℝ)*(1/2:ℝ)^(driftBits ε) < ε := by
    unfold Search.noise at h
    have hh := (Rat.cast_lt (K := ℝ)).mpr h
    push_cast at hh
    exact hh
  have hm : (1/2:ℝ)^(outputBits ε) ≤ (1/2:ℝ)^(driftBits ε) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right _ 64)
  exact (compact_bound _ _).trans_lt (by linarith only [hr,hm])

end Horizon.Shared

end ThreeBody.Space
