module

public import ThreeBody.SpaceFlyoutCentrifugal

/-! # A forced small-separation time in each late window -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace BoundedPair
open Detection (outerRadius innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos)
open Ejection (separation jacobi radialSpeed radialAccel weight force Pass Law reserve Journey)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}
/-- A length of time large enough for the curvature estimate to act. -/
def window (M : Masses) (L : ℝ) := √(40*L^3/gm M)

lemma window_pos (M : Masses) (h : 0 < L) : 0 < window M L :=
  Real.sqrt_pos.mpr (div_pos (mul_pos (by norm_num) (pow_pos h 3)) (gm_pos M))

lemma window_big (M : Masses) (h : 0 < L) :
    L < gm M/(4*L^2)*window M L^2/8 := by
  have hg := gm_pos M
  rw [window,Real.sq_sqrt (by positivity)]
  field_simp
  norm_num

lemma Tail.cooling (i : Tail M e L D f T v) :
    ∀ᶠ t in atTop, ‖Bounds.field M (f t)‖ ≤ gm M/(4*L^2) := by
  have hf : Tendsto (fun t => 2*Detection.attraction M / clearance M L f t^2)
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp i.widen)
  have hh := div_pos (gm_pos M) (mul_pos (by norm_num : (0:ℝ)<4) (sq_pos_of_pos i.pos))
  filter_upwards [eventually_ge_atTop T,hf.eventually (gt_mem_nhds hh)] with t ht hv
  exact (Ejection.disturbance_le M (i.positive ht) (i.clear ht)).trans hv.le

/-- Every sufficiently late window contains a time when the pair is
short relative to the square of its instantaneous angular momentum.
At collision both sides vanish. -/
theorem Tail.close (i : Tail M e L D f T v) (H : Flight M e D f) :
    ∀ᶠ s in atTop, ∃ t ∈ Ioo s (s+window M L),
      gm M*lengthAt f t ≤ 2*‖turn f t‖^2 := by
  obtain ⟨S,hS⟩ := eventually_atTop.1 i.cooling
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop S] with s hs hs'
  have hp := window_pos M i.pos
  have hst := lt_add_of_pos_right s hp
  by_contra! hn
  have hc : ContinuousOn (lengthAt f) (Icc s (s+window M L)) :=
    fun _ hu => ((pair_cont.continuousAt.comp
      (H.laws _ (i.future (hs.trans hu.1))).cont).norm).continuousWithinAt
  have hw := Ejection.midpoint_bound (k:=gm M/(4*L^2)) hst hc (by
    intro u hu
    have ht := hs.trans hu.1.le
    have hr : 0 < lengthAt f u := pos_of_mul_pos_right
      ((mul_nonneg two_pos.le (sq_nonneg _)).trans_lt (hn u hu)) (gm_pos M).le
    have ho := Ejection.outside_regular (i.apart ht) hr
    exact ⟨(length_rate (H.laws _ (i.future ht)) ho).differentiableAt,_,
      curve_rate H (i.future ht) ho,
      curve_le hr (i.short _ ht).le (hn u hu).le (hS u (hs'.trans hu.1.le))⟩)
  rw [add_sub_cancel_left] at hw
  have hmid : lengthAt f ((s+(s+window M L))/2) < L :=
    i.short _ (by linarith only [hs,hp])
  have ha : 0 ≤ lengthAt f s := norm_nonneg _
  have hb : 0 ≤ lengthAt f (s+window M L) := norm_nonneg _
  linarith only [window_big M i.pos,hw,hmid,ha,hb]

end BoundedPair
end Tidal

end ThreeBody.Space
