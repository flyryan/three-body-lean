module

public import ThreeBody.SpatialFamilyHistory

/-! # How far two flights in the same input box can disagree -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Family
open Enclosures.TestFlight (problem)
variable {M : Masses} {Q V X Y : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {a r : ℝ} {ε δ : ℚ}

variable {M' : Masses} {b : Box} {j : Request} {f : ℝ → Triple3}

/-- Two flights in the accepted family share a rational center at the
last time, even when their masses and gravitational constants differ. -/
theorem Outcome.diameter (h : Outcome j b M Q V F) (k : Outcome j b M' X Y f) :
    ‖F j.stop - f j.stop‖ < 2 * (j.tolerance:ℝ) ∧
    ‖deriv F j.stop - deriv f j.stop‖ < 2 * (j.tolerance:ℝ) := by
  have h₁ := h.positions.2
  have h₂ := k.positions.2
  constructor
  · rw [two_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Search.realize b.q) _).trans_lt ?_
    rw [norm_sub_rev (Search.realize b.q)]
    exact add_lt_add h₁.1 h₂.1
  rw [two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Search.realize b.v) _).trans_lt ?_
  rw [norm_sub_rev (Search.realize b.v)]
  exact add_lt_add h₁.2 h₂.2

theorem span {x y : ℝ} {l u : ℚ} (ha : x ∈ Ioo (l:ℝ) (u:ℝ))
    (hb : y ∈ Ioo (l:ℝ) (u:ℝ)) : |x-y| < ((u-l:ℚ):ℝ) := by
  rw [Rat.cast_sub,abs_lt]
  constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]

open Extended

theorem duration_diameter (h : Stable b M Q V F) (k : Stable b M' X Y f) :
    |duration F 0 49 - duration f 0 49| < 108/(10:ℝ)^34 := by
  have hx := h.spent.before49
  have hy := k.spent.before49
  unfold NearTicks at hx hy
  rw [abs_lt] at hx hy ⊢
  norm_num only [Nat.cast_ofNat] at hx hy
  constructor <;> linarith

end Newton.Family

end ThreeBody.Space
