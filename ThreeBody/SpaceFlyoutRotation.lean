module

public import ThreeBody.SpaceFlyoutReach

/-! # Control of the remaining tidal torque without a symmetry assumption. -/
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

/-- A bound for the angular momentum still to be transferred after reaching r. -/
def allowance (M : Masses) (L v r : ℝ) := ((3/4)*(M.G*M.m₁)*L^2/v)/(r-L)^2

lemma allowance_deriv (h : Room M L (f t)) (hv : HasDerivAt f (deriv f t) t) :
    HasDerivAt (fun s => allowance M L v ‖offset M (f s)‖)
      (-((3/2)*(M.G*M.m₁)*L^2/v)*speed M (f t) (deriv f t)/(‖offset M (f t)‖-L)^3) t := by
  have he : 0 < ‖offset M (f t)‖ - L := by linarith only [h.large,h.pos]
  convert! (hasDerivAt_const t ((3/4)*(M.G*M.m₁)*L^2/v)).div
    (((radius_deriv h hv).sub_const L).pow 2) (pow_ne_zero _ he.ne') using 1
  norm_num
  field_simp
  ring

lemma allowance_small (M : Masses) (hl : 0 < L) (hv : 0 < v) (h : 4*L ≤ r) :
    allowance M L v r ≤ M.G*M.m₁/(12*v) := by
  have hp : 0 < r-L := by linarith only [hl,h]
  have h₁ := mul_pos M.grav M.h₁
  have h₂ := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 3*L)
    (show 3*L ≤ r-L by linarith only [h]) 2
  unfold allowance
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h₂ h₁.le]

namespace Reach

lemma remaining (h : Reach M L v j e f T t) : ∃ w : ℝ,
    HasDerivAt (fun s => allowance M L v ‖offset M (f s)‖) w t ∧
    |Burrau.turn (f t) (M.accel (f t))| ≤ -w := by
  have ht := right_mem_Icc.mpr h.time
  have hr := (h.region t ht).toRoom
  have he : 0 < ‖offset M (f t)‖ - L := by linarith only [hr.large,hr.pos]
  have hv := h.initial.test.pace
  have hm := mul_pos M.grav M.h₁
  refine ⟨_,allowance_deriv hr (h.velocity t ht), hr.torque.trans ?_⟩
  rw [←neg_div,neg_mul,neg_neg]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_mul_eq_mul_div _ v _,le_div_iff₀ hv]
  exact mul_le_mul_of_nonneg_left h.rapid.le (by positivity)

theorem change (h : Reach M L v j e f T t) :
    |Burrau.turn (f t) (deriv f t) - Burrau.turn (f T) (deriv f T)| ≤ M.G*M.m₁/(12*v) := by
  have ha : 0 ≤ allowance M L v ‖offset M (f t)‖ := by
    have hm := mul_pos M.grav M.h₁
    have hv := h.initial.test.pace
    unfold allowance
    positivity
  have hb := allowance_small M h.initial.test.length h.initial.test.pace h.initial.dist.le
  have hp := increase (p₀ := fun s => Burrau.turn (f s) (deriv f s) - allowance M L v ‖offset M (f s)‖)
    h.time (fun s hs => by
      obtain ⟨v,hd,hv⟩ := (h.restrict hs).remaining
      exact ⟨_,(turn_deriv (h.velocity s hs) (h.accel s hs)).sub hd,
        by linarith only [(abs_le.mp hv).1]⟩)
  have hq := increase (p₀ := fun s => -Burrau.turn (f s) (deriv f s) - allowance M L v ‖offset M (f s)‖)
    h.time (fun s hs => by
      obtain ⟨v,hd,hv⟩ := (h.restrict hs).remaining
      exact ⟨_,(turn_deriv (h.velocity s hs) (h.accel s hs)).neg.sub hd,
        by linarith only [(abs_le.mp hv).2]⟩)
  rw [abs_le]
  constructor <;> linarith only [ha,hb,hp,hq]

theorem rotation (h : Reach M L v j e f T t) : j ≤ |Burrau.turn (f t) (deriv f t)| := by
  have hb := abs_sub_abs_le_abs_sub (Burrau.turn (f T) (deriv f T)) (Burrau.turn (f t) (deriv f t))
  rw [abs_sub_comm (Burrau.turn (f T) _)] at hb
  linarith only [hb,h.initial.rotation,h.change]

theorem inside (h : Reach M L v j e f T t) : floorRadius M j < ‖pair (f t)‖ ∧ ‖pair (f t)‖ < L := by
  have ht := right_mem_Icc.mpr h.time
  exact ⟨h.initial.test.separate (h.region t ht).toRoom (h.conserved t ht) h.surplus h.rotation,
    h.small⟩

end Reach
end Flyout

end ThreeBody.Space
