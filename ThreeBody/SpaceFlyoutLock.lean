module

public import ThreeBody.SpaceFlyoutEnergy

/-! # Bound the pair away from both escape and collision. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open Burrau
namespace Flyout

variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S t s z u v a b c d r e k L j : ℝ}

/-- A lower radius expressed using only a reserve of projected angular momentum. -/
def floorRadius (M : Masses) (j : ℝ) := j^2/(2*M.G*(M.m₂+M.m₃))

lemma floor_pos (M : Masses) (hj : 0 < j) : 0 < floorRadius M j :=
  div_pos (pow_pos hj 2)
    (mul_pos (mul_pos (by norm_num) M.grav) (add_pos M.h₂ M.h₃))

/-- The two parameters v and j are lower bounds for the radial speed
and the magnitude of the projected angular momentum of the close pair. -/
structure Test (M : Masses) (L v j e : ℝ) : Prop where
  length : 0 < L
  pace : 0 < v
  spin : 0 < j
  threshold : M.G*M.m₂*M.m₃ < L * budget M v e

lemma Test.positive (h : Test M L v j e) : 0 < budget M v e := by
  have ht := (mul_pos (mul_pos M.grav M.h₂) M.h₃).trans h.threshold
  exact pos_of_mul_pos_right ht h.length.le

lemma Test.lock (h : Test M L v j e) (hr : Room M L P)
    (he : M.energyOf P Z ≤ e) (hc : v^2 ≤ credit M P Z) :
    0 < ‖pair P‖ ∧ ‖pair P‖ < L ∧
    ‖pair Z‖^2*‖pair P‖ < 2*M.G*(M.m₂+M.m₃) := by
  have hn := hr.energy he hc
  have hi := inner_pos M
  have ht := h.positive
  have hm := mul_nonneg hi.le (sq_nonneg ‖pair Z‖)
  have hp : 0 < ‖pair P‖ := by
    by_contra! hq
    rw [le_antisymm hq (norm_nonneg _),div_zero] at hn
    linarith only [hn,ht,hm]
  rw [le_div_iff₀ hp] at hn
  refine ⟨hp,?_,?_⟩
  · apply lt_of_mul_lt_mul_right _ ht.le
    linarith only [hn,h.threshold,mul_nonneg hm hp.le]
  apply lt_of_mul_lt_mul_left _ hi.le
  have hw : innerMass M * (2 * M.G * (M.m₂ + M.m₃)) = 2 * (M.G*M.m₂*M.m₃) := by
    have hv := add_pos M.h₂ M.h₃
    unfold innerMass
    field_simp
  rw [hw]
  linarith only [hn,mul_pos ht hp]

theorem Test.separate (h : Test M L v j e) (hr : Room M L P)
    (he : M.energyOf P Z ≤ e) (hc : v^2 ≤ credit M P Z) (hj : j ≤ |Burrau.turn P Z|) :
    floorRadius M j < ‖pair P‖ := by
  obtain ⟨hp,_,hu⟩ := h.lock hr he hc
  have hw := (pow_le_pow_left₀ h.spin.le hj 2).trans
    (show |Burrau.turn P Z|^2 ≤ ‖pair P‖^2*‖pair Z‖^2 by
      rw [sq_abs]; exact det_square _ _)
  rw [floorRadius, div_lt_iff₀ (mul_pos (mul_pos (by norm_num : (0:ℝ)<2)
    M.grav) (add_pos M.h₂ M.h₃))]
  linarith only [hw,mul_lt_mul_of_pos_right hu hp]

end Flyout

end ThreeBody.Space
