module

public import ThreeBody.FlySail

/-! # An escaping end has infinite height and infinite physical time -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

variable {z : ℝ → Phase}

theorem Future.diverges (H : Future z) (G : Leaving (z 0)) :
    Tendsto (height ∘ z) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop 0,
    eventually_ge_atTop (20 + 5 * clockCost (z 0) * (b - height (z 0)))] with t ht hi
  have hu := (H.part t).height_gain G ht
  have hh := le_of_mul_le_mul_left (le_of_add_le_add_left (hi.trans hu))
    (mul_pos (by norm_num) (cost_pos _))
  change b ≤ height (z t)
  linarith only [hh]

namespace Sails
variable (H : Sails d z)
include H

theorem far : Tendsto (fun t => ‖outer (z t)‖) atTop atTop := by
  obtain ⟨S,_,w,W,G,hw⟩ := H.tail
  have ht : Tendsto (fun t : ℝ => t-S) atTop atTop := tendsto_atTop_add_const_right _ _
    tendsto_id |>.congr' (Eventually.of_forall fun t => (sub_eq_add_neg t S).symm)
  have ha := (W.diverges G).comp ht
  apply tendsto_atTop_mono _ ha
  intro t
  simp only [Function.comp_apply,hw,add_sub_cancel]
  exact height_le _

theorem cost {f : ℝ → ℝ} (hf : Continuous f) (hp : ∀ t ≥ 0, 0 ≤ f t)
    (he : ∀ t ≥ 0, f t = length (z t)) :
    ∃ K : ℝ, 0 < K ∧ ∀ t ≥ 0, t ≤ K * (1 + ∫ u in (0:ℝ)..t, f u) := by
  obtain ⟨S,hs,w,W,G,hw⟩ := H.tail
  have h₀ := cost_pos (w 0)
  refine ⟨S+20+clockCost (w 0),by positivity,fun t ht => ?_⟩
  have hi : 0 ≤ ∫ u in (0:ℝ)..t, f u := intervalIntegral.integral_nonneg ht fun _ h => hp _ h.1
  have hb := mul_nonneg (show 0 ≤ S+20 by positivity) hi
  rcases le_total t S with hn|hn
  · linarith only [h₀,hb,hn,mul_nonneg h₀.le hi]
  have hc := (W.part (t-S)).integral_gain G (sub_nonneg.mpr hn) hs.le hf hp
    (fun r hr => by rw [hw,he _ (add_nonneg hs.le hr)])
  rw [add_sub_cancel] at hc
  linarith only [hc,hb,h₀]

end Sails

end ThreeBody.Release.Escape.Lift
