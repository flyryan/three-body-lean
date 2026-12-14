module

public import ThreeBody.SpaceFlyoutLoss

/-! # An instantaneous escape test succeeds at every sufficiently late time -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal

namespace Detection
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j : ℝ}

lemma length_bound (hr : 0 < innerRadius P) (hd : 0 < d) (he : specific M P Z ≤ -d) :
    length M P Z ≤ 4*gm M/d := by
  have hb := (bound_iff hr).mpr (show specific M P Z < 0 by linarith)
  have hl := length_pos hr hb
  rw [le_div_iff₀ hd]
  linarith only [(product_bounds hr hb).2,
    mul_le_mul_of_nonneg_right he hl.le]

lemma Outgoing.admits (o : Outgoing M f B U v) (hj : 0 < j) (hd : 0 < d) :
    ∀ᶠ t in atTop, 0 < innerRadius (f t) →
      j ≤ ‖spin (f t) (deriv f t)‖ → specific M (f t) (deriv f t) ≤ -d →
      Guard M (f t) (deriv f t) := by
  let L := 4*gm M/d
  have hv := o.pace
  have hk := gm_pos M
  have hg := positive_attraction M
  have h₄ : Tendsto (fun t => rho M f t ^ 4) atTop atTop :=
    (tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp o.unbounded
  have hs := o.unbounded.const_mul_atTop (by positivity : 0 < 3*v^2)
  have hw := h₄.const_mul_atTop (by positivity : 0 < gm M*v^2)
  have ht := h₄.const_mul_atTop (by positivity : 0 < j^2*v^2)
  filter_upwards [eventually_ge_atTop U, o.unbounded.eventually (eventually_gt_atTop (2*L)),
    hs.eventually (eventually_gt_atTop (16*gravity M)),
    hw.eventually (eventually_gt_atTop (32*attraction M^2*L^3)),
    ht.eventually (eventually_gt_atTop (36*attraction M^2*L^4))] with t hu h₁ h₂ h₃ h₅
  intro hr hJ he
  have hb := (bound_iff hr).mpr (show specific M (f t) (deriv f t) < 0 by linarith)
  have hl : length M (f t) (deriv f t) ≤ L := length_bound hr hd he
  have hp := length_pos hr hb
  have hy : 0 ≤ outerRadius M (f t) := norm_nonneg _
  have hz : v ≤ Flyout.speed M (f t) (deriv f t) := (o.rapid t hu).le
  refine ⟨hr,hb,(mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2)).trans_lt h₁,
    hv.trans_le hz, h₂.trans_le ?_,lt_of_le_of_lt ?_ (h₃.trans_le ?_),
    lt_of_le_of_lt ?_ (h₅.trans_le ?_)⟩
  · change 3*v^2 * outerRadius M (f t) ≤ _
    gcongr
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hl 3) (by positivity)
  · change gm M*v^2 * (outerRadius M (f t))^4 ≤ _
    gcongr
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hl 4) (by positivity)
  change j^2*v^2*(outerRadius M (f t))^4 ≤ _
  gcongr

theorem Annulus.eventual_guard (h : Annulus f D T a B) (H : MaximalFlight M Q V D f)
    (o : Outgoing M f B U v) :
    ∀ᶠ t in atTop, Guard M (f t) (deriv f t) := by
  let j := √(gm M*a/2)/2
  have hj : 0 < j :=
    div_pos (Real.sqrt_pos.mpr (div_pos (mul_pos (gm_pos M) h.lower) (by norm_num))) (by norm_num)
  have hd : 0 < gm M/B/4 := div_pos (div_pos (gm_pos M) h.upper) (by norm_num)
  have hp (t : ℝ) (ht : T ≤ t) : 0 < innerRadius (f t) :=
    h.lower.trans_le (h.pairBounds t ht).1
  have hj' : ∀ᶠ t in atTop, j ≤ ‖spin (f t) (deriv f t)‖ :=
    (h.spin_floor H o).mono fun _ hx => hx.le
  obtain ⟨t,he,⟨ht,hg,hr⟩⟩ := ((h.binding H o).and_eventually
    ((eventually_ge_atTop T).and ((o.admits hj hd).and hj'))).exists
  have hc := hg (hp t ht) hr he.le
  let k := hc.settings
  have hm : k.Future f D t := hc.passes.future (h.domain ht) H
  filter_upwards [eventually_ge_atTop t, o.admits hj (div_pos (gm_pos M) k.length),
      hj'] with s hs hy hJ
  exact hy (hp s (ht.trans hs)) hJ
    ((le_add_of_nonneg_right (k.cost_nonneg k.work_pos.le (f s))).trans (hm.energy s hs).le)

end Detection

end Tidal

end ThreeBody.Space
