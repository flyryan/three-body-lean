module

public import ThreeBody.SpaceEarlyGeometry

/-! # Cancellation of the outer potential against the radial energy reserve. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
namespace Burrau
open Seven (masses initial)
namespace Early

variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S t s z u v a b c d r e k : ℝ}

lemma energy_balance (h : Room P) (he : masses.energyOf P Z ≤ -64/5)
    (hc : 9/2 ≤ reserve P Z) : 10/9*‖pair Z‖^2 + 1429/80 ≤ 20/‖pair P‖ := by
  have hp := h.binding
  have hv : (radial P Z)^2 ≤ ‖away Z‖^2 := by
    unfold radial
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (projection _ (away Z) h.pos) 2
  rw [Masses.energyOf,Masses.binding] at he
  change masses.spread Z / 2 - (1*3*4/‖P.2.1-P.1‖ + 1*4*5/‖pair P‖ +
    1*3*5/‖P.2.2-P.1‖) ≤ -64/5 at he
  rw [relative_energy] at he
  unfold reserve at hc
  linarith only [hp,hv,he,hc]

theorem locked (h : Room P) (he : masses.energyOf P Z ≤ -64/5)
    (hc : 9/2 ≤ reserve P Z) :
    0 < ‖pair P‖ ∧ ‖pair P‖ < 9/8 ∧ ‖pair Z‖^2*‖pair P‖ < 18 := by
  have hq := energy_balance h he hc
  have hp : 0 < ‖pair P‖ := by
    by_contra! hn
    rw [le_antisymm hn (norm_nonneg _),div_zero] at hq
    linarith only [hq,sq_nonneg ‖pair Z‖]
  rw [le_div_iff₀ hp] at hq
  exact ⟨hp,by linarith only [hq,mul_nonneg (sq_nonneg ‖pair Z‖) hp.le],
    by linarith only [hq,hp]⟩

theorem locked_apart (h : Room P) (he : masses.energyOf P Z ≤ -64/5)
    (hc : 9/2 ≤ reserve P Z) (hj : 1/4 ≤ |turn P Z|) : 1/288 < ‖pair P‖ := by
  obtain ⟨hp,_,hu⟩ := locked h he hc
  have hw := (pow_le_pow_left₀ (by norm_num) hj 2).trans
    (show |turn P Z|^2 ≤ ‖pair P‖^2*‖pair Z‖^2 by
      rw [sq_abs]; exact det_square _ _)
  linarith only [hw,mul_lt_mul_of_pos_right hu hp]

/-- Conditions at a single ordinary instant. The middle two bounds imply a
positive speed even at infinity. -/
structure Leaving (P Z : Triple3) : Prop where
  small : ‖pair P‖ < 6/5
  dist : 47/10 < ‖away P‖
  forward : 0 < radial P Z
  surplus : 9/2 ≤ reserve P Z
  spin : 67/200 ≤ |turn P Z|

structure Region (P : Triple3) : Prop extends Room P where
  lower : 1/288 ≤ ‖pair P‖

lemma Leaving.region (h : Leaving P Z) (he : masses.energyOf P Z ≤ -64/5) : Region P := by
  have hr : Room P := ⟨h.small.le,h.dist.le⟩
  exact ⟨hr,(locked_apart hr he h.surplus (by linarith only [h.spin])).le⟩

lemma Region.apart (h : Region P) : Newton.Apart P (1/288) := by
  obtain ⟨ha,hb⟩ := h.toRoom.clear
  have hd := h.dist
  exact ⟨by linarith only [ha,hd],h.lower,by linarith only [hb,hd]⟩

end Early

end Burrau

end ThreeBody.Space
