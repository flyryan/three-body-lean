module

public import ThreeBody.SpaceSharedFull

/-! # An arbitrary absolute starting time for a reused table -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Horizon
namespace Shared
open Steps
variable {M : Masses} {z : ℝ → Phase} {e s u h t b d T L ε : ℝ} {A B I : Sphere}
  {m j k N : ℕ} {l r : ℚ} {back : Bool} {P : Plan} {x y : E} {X V : Triple3}
  {i : Choices} {D : Set ℝ} {f : ℝ → Triple3}

variable {C : Cache Sphere} {v : Trial P}

/-- The meter origin of a cache need not be the zero of the physical
clock. There is no recentering of the clock in this theorem. -/
lemma Accurate.shift_center (hC : Accurate P M e (globe M e z s) C)
    (H : Run M e z) (back : Bool) (hj : j ≤ P.steps) :
    dev (globe M e z (s + Steps.center (width M e) back j) -
      (C.page back j).1) ≤ Steps.allowance (terms P) j := by
  induction j with
  | zero =>
    rw [Steps.center,elapsed,add_zero,allowance_first]
    exact (dev_block _).trans (mul_le_mul_of_nonneg_left (hC.start back) (by norm_num))
  | succ j ih =>
    have h := ih (Nat.le_of_succ_le hj)
    have hd := h.trans (allowance_small (m := P.steps+1)
      ((Nat.le_of_succ_le hj).trans (Nat.le_succ _)) P.bits)
    rw [Steps.center,elapsed,←add_assoc,allowance_step]
    exact (tight_local (bounded_globe H) (sq_pack _ _) (turn_size back).le hd _
      (hC.jump back j hj)).trans
      (add_le_add (mul_le_mul_of_nonneg_left h (by norm_num)) le_rfl)

lemma Accurate.shift_probe (hC : Accurate P M e (globe M e z s) C)
    (H : Run M e z) (back : Bool) (hj : j ≤ P.steps) (hu : |u| ≤ 1/2)
    (hr : ‖advance M e (terms P) u (C.page back j).1 - A‖ ≤ noise P) :
    ‖refocus M e z (s + Steps.center (width M e) back j) u - A‖ ≤ (1/2:ℝ)^P.bits := by
  have h := hC.shift_center H back hj
  have hd := h.trans (allowance_small (hj.trans (Nat.le_succ _)) P.bits)
  have h' : dev (refocus M e z (s + Steps.center (width M e) back j) u - A) ≤
      Steps.allowance (terms P) (j+1) := by
    rw [allowance_step]
    exact (tight_local (bounded_globe H) (sq_pack _ _) hu hd _ hr).trans
      (add_le_add (mul_le_mul_of_nonneg_left h (by norm_num)) le_rfl)
  exact ((block_dev _).trans h').trans ((allowance_bound (Nat.succ_le_succ hj) _).le.trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)))

theorem Accurate.shift_sound (hC : Accurate P M e (globe M e z s) C)
    (H : Run M e z) (hp : Pass T ε C v) :
    T ∈ lifetime M e z ∧ ‖orbit M e z T - projected M (C.read (siteLeft v))‖ < ε := by
  unfold Pass at hp
  have hj := Nat.le_of_lt_succ v.2.1.isLt
  apply hp.sound (s := s + Steps.center (width M e) v.1 v.2.1) H
  · have hl := (edge_left _ _).trans hp.inside
    exact hC.shift_probe H _ hj hl (hC.node _ _ hj _ (siteLeft v).2.2.isLt hl)
  have hr := (edge_right _ _).trans hp.inside
  rw [right_eq_left] at hr ⊢
  exact hC.shift_probe H _ hj hr (hC.node _ _ hj _ (siteRight v).2.2.isLt hr)

end Shared
end Horizon

end ThreeBody.Space
