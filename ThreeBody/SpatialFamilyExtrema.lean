module

public import ThreeBody.SpatialFamilyEvents

/-! # Longest and shortest visits under the timing bounds -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Family
open Enclosures.TestFlight (problem)
variable {M : Masses} {Q V X Y : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {a r : ℝ} {ε δ : ℚ}

open Extended

/-- The second visit is shortest and the twentieth is longest. The
comparison uses upper and lower bounds from different visits. -/
def Shorter (i j : Fin 27) :=
  (clock49 i).d - (clock49 i).a < (clock49 j).c - (clock49 j).b

instance (i j : Fin 27) : Decidable (Shorter i j) := by unfold Shorter; infer_instance

set_option maxHeartbeats 4000000 in
theorem order_bounds : ∀ i : Fin 27,
    (i ≠ 1 → Shorter 1 i) ∧ (i ≠ 19 → Shorter i 19) := by decide +kernel

variable {u v w : Fin 27 → ℝ} {i j : Fin 27}

theorem length_lt (hp : Surface.Profile F 0 49 twentySeven clock49 u v w)
    (h : Shorter i j) : w i - u i < w j - u j := by
  have h₁ := sub_lt_sub (hp.exits i).2 (hp.entries i).1
  have h₂ := sub_lt_sub (hp.exits j).1 (hp.entries j).2
  unfold Shorter at h
  exact h₁.trans ((show ((clock49 i).d:ℝ) - (clock49 i).a <
    ((clock49 j).c:ℝ) - (clock49 j).b by exact_mod_cast h).trans h₂)

theorem extremes (hp : Surface.Profile F 0 49 twentySeven clock49 u v w) (i : Fin 27) :
    (i ≠ 1 → w 1-u 1 < w i-u i) ∧ (i ≠ 19 → w i-u i < w 19-u 19) :=
  ⟨fun h => length_lt hp ((order_bounds i).1 h),fun h => length_lt hp ((order_bounds i).2 h)⟩

end Newton.Family

end ThreeBody.Space
