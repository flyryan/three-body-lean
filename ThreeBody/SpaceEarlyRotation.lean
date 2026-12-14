module

public import ThreeBody.SpaceEarlyVelocity

/-! # Finite total torque and a positive lower bound on the inner distance. -/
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
/-- Remaining possible change of the projected angular momentum. -/
def allowance (r : ℝ) : ℝ := (1215/896)/(r-2/3)^2

lemma allowance_deriv (h : Room (f t)) (hv : HasDerivAt f (deriv f t) t) :
    HasDerivAt (fun s => allowance ‖away (f s)‖)
      (-(1215/448)*radial (f t) (deriv f t)/(‖away (f t)‖-2/3)^3) t := by
  have he : 0 < ‖away (f t)‖ - 2/3 := by linarith only [h.dist]
  convert! (hasDerivAt_const t (1215/896:ℝ)).div
    (((radius_deriv h hv).sub_const (2/3)).pow 2) (pow_ne_zero _ he.ne') using 1
  norm_num
  field_simp
  ring

lemma allowance_small (h : 47/10 ≤ r) : allowance r ≤ 17/200 := by
  have hp : 0 < r-2/3 := by linarith only [h]
  rw [allowance,div_le_iff₀ (by positivity)]
  nlinarith only [h]

namespace Reach

lemma remaining (h : Reach f T t) : ∃ v : ℝ,
    HasDerivAt (fun s => allowance ‖away (f s)‖) v t ∧
    |turn (f t) (masses.accel (f t))| ≤ -v := by
  have ht := right_mem_Icc.mpr h.time
  have hr := (h.region t ht).toRoom
  have he : 0 < ‖away (f t)‖ - 2/3 := by linarith only [hr.dist]
  refine ⟨_,allowance_deriv hr (h.velocity t ht), (hr.torque h.small.le).trans ?_⟩
  rw [←neg_div]
  exact div_le_div_of_nonneg_right (by linarith only [h.speed]) (by positivity)

theorem change (h : Reach f T t) :
    |turn (f t) (deriv f t) - turn (f T) (deriv f T)| ≤ 17/200 := by
  have ha : 0 ≤ allowance ‖away (f t)‖ := by unfold allowance; positivity
  have hb := allowance_small h.initial.dist.le
  have hp := increase (p₀ := fun s => turn (f s) (deriv f s) - allowance ‖away (f s)‖)
    h.time (fun s hs => by
      obtain ⟨v,hd,hv⟩ := (h.restrict hs).remaining
      exact ⟨_,(turn_deriv (h.velocity s hs) (h.accel s hs)).sub hd,
        by linarith only [(abs_le.mp hv).1]⟩)
  have hq := increase (p₀ := fun s => -turn (f s) (deriv f s) - allowance ‖away (f s)‖)
    h.time (fun s hs => by
      obtain ⟨v,hd,hv⟩ := (h.restrict hs).remaining
      exact ⟨_,(turn_deriv (h.velocity s hs) (h.accel s hs)).neg.sub hd,
        by linarith only [(abs_le.mp hv).2]⟩)
  rw [abs_le]
  constructor <;> linarith only [ha,hb,hp,hq]

theorem rotation (h : Reach f T t) : 1/4 ≤ |turn (f t) (deriv f t)| := by
  have hb := abs_sub_abs_le_abs_sub (turn (f T) (deriv f T)) (turn (f t) (deriv f t))
  rw [abs_sub_comm (turn (f T) _)] at hb
  linarith only [hb,h.initial.spin,h.change]

theorem inside (h : Reach f T t) : 1/288 < ‖pair (f t)‖ ∧ ‖pair (f t)‖ < 6/5 := by
  have ht := right_mem_Icc.mpr h.time
  exact ⟨locked_apart (h.region t ht).toRoom (h.conserved t ht) h.surplus h.rotation,
    h.small.trans (by norm_num)⟩

end Reach

end Early

end Burrau

end ThreeBody.Space
