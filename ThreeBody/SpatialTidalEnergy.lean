module

public import ThreeBody.SpatialTidalBounds

/-! # A sharp radius times velocity bound and a barrier against collision -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal
open Burrau Flyout
variable {P Z : Triple3} {B C U W : E} {j v l : ℝ}

namespace Bounds
variable {b : Bounds M}

lemma confine (he : specific M P Z ≤ -(gm M/b.L)) :
    0 < ‖pair P‖ ∧ ‖pair P‖ ≤ b.L ∧ ‖pair P‖ * ‖pair Z‖ ≤ b.cap := by
  have hm := gm_pos M
  have hl := b.length
  unfold specific at he
  have hh := div_pos hm hl
  have hp : 0 < ‖pair P‖ := by
    by_contra! hq
    rw [le_antisymm hq (norm_nonneg _),div_zero] at he
    linarith only [he,hh,sq_nonneg ‖pair Z‖]
  field_simp at he
  have hv := mul_nonneg (mul_nonneg hl.le hp.le) (sq_nonneg ‖pair Z‖)
  refine ⟨hp,le_of_mul_le_mul_left ?_ hm,le_of_sq_le_sq ?_ b.cap_pos.le⟩
  · linarith only [he,hv]
  rw [mul_pow,cap,Real.sq_sqrt (by positivity)]
  apply le_of_mul_le_mul_left _ hl
  linarith only [mul_le_mul_of_nonneg_right he hp.le,
    mul_nonneg hm.le (sq_nonneg (b.L-2*‖pair P‖))]

lemma interior (he : specific M P Z < -(gm M/b.L)) (hj : b.j ≤ ‖spin P Z‖) :
    b.minimum < ‖pair P‖ ∧ ‖pair P‖ < b.L := by
  have hm := gm_pos M
  have hl := b.length
  have hp := (confine he.le).1
  have hn : ‖pair Z‖^2 * ‖pair P‖ < 2*gm M := by
    have hu : ‖pair Z‖^2/2 < gm M / ‖pair P‖ := by
      linarith only [he,div_pos hm hl,show specific M P Z =
        ‖pair Z‖^2/2-gm M/‖pair P‖ from rfl]
    rw [lt_div_iff₀ hp] at hu
    linarith only [hu]
  constructor
  · have hh := pow_le_pow_left₀ b.angular.le (hj.trans (moment_le _ _)) 2
    rw [mul_pow] at hh
    change b.j^2/(2*M.G*(M.m₂+M.m₃)) < _
    rw [mul_assoc,←gm,div_lt_iff₀ (by positivity)]
    linarith only [hh,mul_lt_mul_of_pos_right hn hp]
  unfold specific at he
  field_simp at he
  apply lt_of_mul_lt_mul_left _ hm.le
  linarith only [he,mul_nonneg (mul_nonneg hl.le hp.le) (sq_nonneg ‖pair Z‖)]

lemma Check.inside (h : b.Check P Z) : b.minimum < ‖pair P‖ ∧ ‖pair P‖ < b.L :=
  interior ((le_add_of_nonneg_right (b.cost_nonneg b.work_pos.le P)).trans_lt h.binding)
    ((le_add_of_nonneg_right (b.cost_nonneg b.torque_pos.le P)).trans h.rotating)

end Bounds

end Tidal

end ThreeBody.Space
