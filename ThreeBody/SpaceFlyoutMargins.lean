module

public import ThreeBody.SpaceFlyoutRecognition

/-! # Finite times for detecting a hyperbolic binary -/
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

/-- Observable margins. The radius bound can be obtained from the
specific energy of the pair, with no restriction on mass ratios. -/
structure Margins (M : Masses) (L R s j : ℝ) : Prop where
  length : 0 < L
  pace : 0 < s
  rotation : 0 < j
  distance : 2*L < R
  flight : 16*gravity M < 3*s^2*R
  binding : 32*attraction M^2*L^3 < gm M*s^2*R^4
  impulse : 36*attraction M^2*L^4 < j^2*s^2*R^4

variable {R : ℝ}

theorem Margins.imply (h : Margins M L R s j) (hp : 0 < innerRadius P)
    (hd : 0 < d) (hL : 4*gm M/d ≤ L) (he : specific M P Z ≤ -d)
    (hr : R ≤ outerRadius M P) (hs : s ≤ Flyout.speed M P Z)
    (hj : j ≤ ‖spin P Z‖) : Test M P Z := by
  have hl := (length_bound hp hd he).trans hL
  have hb := (bound_iff hp).mpr (show specific M P Z < 0 by linarith only [hd,he])
  have hu := length_pos hp hb
  have hv := h.pace
  have hw := h.rotation
  have hg := gm_pos M
  have hx : 0 < R := by linarith only [h.distance,h.length]
  have hy := hx.trans_le hr
  refine test_iff_guard.mpr ⟨hp,hb,lt_of_le_of_lt ?_ (h.distance.trans_le hr),
    hv.trans_le hs,h.flight.trans_le ?_,lt_of_le_of_lt ?_ (h.binding.trans_le ?_),
    lt_of_le_of_lt ?_ (h.impulse.trans_le ?_)⟩ <;> gcongr

/-- A sufficient finite delay after a successful tail estimate. Both the
starting bound on the outer radius and its subsequent growth are used. -/
theorem Margins.after {k : Bounds M} (h : Margins M (4*k.L) R k.v k.j)
    (H : k.Future f D T) (ht : T ≤ t)
    (hR : R ≤ outerRadius M (f T)+k.v*(t-T)) :
    t ∈ D ∧ Test M (f t) (deriv f t) := by
  have hp := k.lower.trans (H.pair_bounds t ht).1
  refine ⟨H.domain ht,h.imply hp (div_pos (gm_pos M) k.length) ?_ ?_
    (hR.trans (H.distance t ht)) (H.speed_bound t ht).le ?_⟩
  · have := k.length
    have := gm_pos M
    apply le_of_eq
    field_simp
  · exact (le_add_of_nonneg_right (k.cost_nonneg k.work_pos.le (f t))).trans (H.energy t ht).le
  · exact (le_add_of_nonneg_right (k.cost_nonneg k.torque_pos.le (f t))).trans (H.angular t ht)

lemma radius_obstruction (h : Test M P Z) :
    8*innerRadius P < outerRadius M P := by
  have hb := test_iff_guard.mp h
  have hu : 0 ≤ innerRadius P := norm_nonneg _
  have hw : 4*innerRadius P ≤ length M P Z := by
    rw [length,le_div_iff₀ hb.bound]
    unfold binding
    nlinarith only [show 0 ≤ innerRadius P ^ 3 * ‖pair Z‖ ^ 4 by positivity]
  linarith only [hw,hb.distance]

end Detection

end Tidal

end ThreeBody.Space
