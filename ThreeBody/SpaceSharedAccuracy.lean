module

public import ThreeBody.SpaceSharedCount

/-! # A common truncation order for all candidate times and all prior centers -/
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

variable {C : Cache Sphere} {a : Driver Sphere}

def noise (P : Plan) : ℝ := (1/2:ℝ)^terms P

lemma noise_pos (P : Plan) : 0 < noise P := by
  unfold noise
  positivity

/-- A contract on actual materialized pages. The bounds concern total
errors with respect to the finite polynomial at the approximate center.
Both the coefficient and evaluation errors can vary from page to page. -/
structure Accurate (P : Plan) (M : Masses) (e : ℝ) (I : Sphere) (C : Cache Sphere) : Prop where
  size : ∀ back, ∀ j ≤ P.steps, (C.page back j).2.size = terms P
  start : ∀ back, ‖I - (C.page back 0).1‖ ≤ noise P
  jump : ∀ back, ∀ j < P.steps,
    ‖advance M e (terms P) (Steps.turn back) (C.page back j).1 -
        (C.page back (j+1)).1‖ ≤ noise P
  node : ∀ back, ∀ j ≤ P.steps, ∀ k < P.nodes+4,
    |(left P.nodes k:ℝ)| ≤ 1/2 →
    ‖advance M e (terms P) (left P.nodes k) (C.page back j).1 -
        C.node back j k‖ ≤ noise P

def Allowed (P : Plan) (M : Masses) (e : ℝ) (I : Sphere) (a : Driver Sphere) :=
  Accurate P M e I (a.build P.steps)

theorem Allowed.price (ha : Allowed P M e I a) :
    a.counted P.steps = (a.build P.steps,cost P) :=
  a.counted_eq (P := P) (Accurate.size ha)

/-- The extra step in the common term count reserves room for any final probe. -/
lemma Accurate.center (hC : Accurate P M e (pack (z 0) 0) C)
    (H : Run M e z) (back : Bool) (hj : j ≤ P.steps) :
    dev (globe M e z (Steps.center (width M e) back j) -
      (C.page back j).1) ≤ Steps.allowance (terms P) j := by
  induction j with
  | zero =>
    rw [Steps.center,elapsed,H.globe_zero,allowance_first]
    exact (dev_block _).trans (mul_le_mul_of_nonneg_left (hC.start back) (by norm_num))
  | succ j ih =>
    have h := ih (Nat.le_of_succ_le hj)
    have hd := h.trans (allowance_small (m := P.steps+1)
      ((Nat.le_of_succ_le hj).trans (Nat.le_succ _)) P.bits)
    rw [Steps.center,elapsed,allowance_step]
    exact (tight_local (bounded_globe H) (sq_pack _ _) (turn_size back).le hd _
      (hC.jump back j hj)).trans
      (add_le_add (mul_le_mul_of_nonneg_left h (by norm_num)) le_rfl)

lemma Accurate.probe (hC : Accurate P M e (pack (z 0) 0) C)
    (H : Run M e z) (back : Bool) (hj : j ≤ P.steps) (hu : |u| ≤ 1/2)
    (hr : ‖advance M e (terms P) u (C.page back j).1 - A‖ ≤ noise P) :
    ‖frame M e z back j u - A‖ ≤ (1/2:ℝ)^P.bits := by
  have h := hC.center H back hj
  have hd := h.trans (allowance_small (hj.trans (Nat.le_succ _)) P.bits)
  have h' : dev (frame M e z back j u - A) ≤ Steps.allowance (terms P) (j+1) := by
    rw [allowance_step]
    exact (tight_local (bounded_globe H) (sq_pack _ _) hu hd _ hr).trans
      (add_le_add (mul_le_mul_of_nonneg_left h (by norm_num)) le_rfl)
  exact ((block_dev _).trans h').trans ((allowance_bound (Nat.succ_le_succ hj) _).le.trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)))

lemma Accurate.left_close (hC : Accurate P M e (pack (z 0) 0) C)
    (H : Run M e z) (v : Trial P) (hu : |(left P.nodes v.2.2:ℝ)| ≤ 1/2) :
    ‖frame M e z v.1 v.2.1 (left P.nodes v.2.2) - C.read (siteLeft v)‖ ≤
      (1/2:ℝ)^P.bits :=
  hC.probe H _ (Nat.le_of_lt_succ v.2.1.isLt) hu
    (hC.node _ _ (Nat.le_of_lt_succ v.2.1.isLt) _ (siteLeft v).2.2.isLt hu)

lemma Accurate.right_close (hC : Accurate P M e (pack (z 0) 0) C)
    (H : Run M e z) (v : Trial P) (hu : |(right P.nodes v.2.2:ℝ)| ≤ 1/2) :
    ‖frame M e z v.1 v.2.1 (right P.nodes v.2.2) - C.read (siteRight v)‖ ≤
      (1/2:ℝ)^P.bits := by
  rw [right_eq_left] at hu ⊢
  exact hC.probe H _ (Nat.le_of_lt_succ v.2.1.isLt) hu
    (hC.node _ _ (Nat.le_of_lt_succ v.2.1.isLt) _ (siteRight v).2.2.isLt hu)

end Shared
end Horizon

end ThreeBody.Space
