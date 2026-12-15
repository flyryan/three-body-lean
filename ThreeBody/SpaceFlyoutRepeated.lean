module

public import ThreeBody.SpaceFlyoutBend

/-! # A uniform recurrence window for collinear binary collisions -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Ejection
open Detection (outerRadius innerRadius gravity rho slope height)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}

namespace Line

lemma fixed (H : MaximalFlight M Q V D f) (hq : Inline Q) (hv : Inline V)
    (ht : t ∈ D) : Inline (f t) := Frame.fixed flip H hq hv ht

/-- A bounded pair confined to the line cannot avoid collision all
the way across this window. No hypothesis on incoming velocity, nor
on whether either endpoint of the window is already a contact. -/
theorem hit (H : MaximalFlight M Q V D f) (hq : Inline Q) (hv : Inline V)
    (hst : s < t) (hs : s ∈ D) (ht : t ∈ D)
    (hd : 0 < d) (ha : ∀ u ∈ Icc s t, d ≤ separation (f u))
    (hb : ∀ u ∈ Icc s t, innerRadius (f u) ≤ B)
    (hk : k ≤ gm M / B^2 - 2 * Detection.attraction M / d^2)
    (hw : B < k*(t-s)^2/8) :
    ∃ u ∈ Ioo s t, (f u).2.1 = (f u).2.2 := by
  by_contra! hn
  have hi := H.flight.interval.Icc_subset hs ht
  have hc : ContinuousOn (fun u => |coord f u|) (Icc s t) :=
    fun _ hu => (coord_cont (H.flight.laws _ (hi hu))).abs.continuousWithinAt
  have hm : (|coord f s|+|coord f t|)/2 + k*(t-s)^2/8 ≤ |coord f ((s+t)/2)| := by
    apply midpoint_bound (g:=fun v => |coord f v|) hst hc
    intro u hu
    have hx := Ioo_subset_Icc_self hu
    have hp : 0 < innerRadius (f u) := norm_pos_iff.mpr (sub_ne_zero.mpr (hn u hu).symm)
    obtain ⟨hd',a,hg,he⟩ := bending H.flight (hi hx) (fixed H hq hv (hi hx))
      hd (ha u hx) hp (hb u hx)
    exact ⟨hd',a,hg,by linarith only [he,hk]⟩
  have hm' : (s+t)/2 ∈ Icc s t := ⟨by linarith only [hst],by linarith only [hst]⟩
  rw [coord_abs (fixed H hq hv (hi hm'))] at hm
  linarith only [hm,hb _ hm',hw,abs_nonneg (coord f s),abs_nonneg (coord f t)]

/-- For any energy, once a collinear body escapes to infinity and
the other two stay bounded relative to one another, their collisions
recur in windows of one fixed length. -/
theorem recurring (H : MaximalFlight M Q V D f) (hq : Inline Q) (hv : Inline V)
    (hf : ∀ᶠ t in atTop, t ∈ D) (ha : Tendsto (fun t => separation (f t)) atTop atTop)
    (hb : ∀ᶠ t in atTop, innerRadius (f t) ≤ B) (hp : 0 < B) :
    ∃ w : ℝ, 0 < w ∧ ∀ᶠ s in atTop, ∃ u ∈ Ioo s (s+w), (f u).2.1 = (f u).2.2 := by
  let k := (gm M / B^2)/2
  have hk := div_pos (div_pos (gm_pos M) (pow_pos hp 2)) two_pos
  let d := √(2*Detection.attraction M/k)
  have he := Detection.positive_attraction M
  have hd : 0 < d := Real.sqrt_pos.mpr (div_pos (mul_pos two_pos he) hk)
  have hi : k ≤ gm M / B^2 - 2*Detection.attraction M/d^2 := by
    have hx : d^2 = 2*Detection.attraction M/k :=
      Real.sq_sqrt (div_pos (mul_pos two_pos he) hk).le
    rw [hx,div_div_eq_mul_div,mul_div_cancel_left₀ _ (mul_pos two_pos he).ne']
    unfold k
    linarith
  let w := √(16*B/k)
  have hw : 0 < w := Real.sqrt_pos.mpr (div_pos (by positivity) hk)
  have hj : B < k*w^2/8 := by
    rw [show w^2 = 16*B/k from Real.sq_sqrt (div_pos (by positivity) hk).le,
      mul_div_cancel₀ _ hk.ne']
    linarith only [hp]
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hf.and ((ha.eventually (eventually_ge_atTop d)).and hb))
  refine ⟨w,hw,?_⟩
  filter_upwards [eventually_ge_atTop T] with s hs
  exact hit H hq hv (lt_add_of_pos_right s hw) (hT _ hs).1
    (hT _ (hs.trans (le_add_of_nonneg_right hw.le))).1 hd
    (fun _ hu => (hT _ (hs.trans hu.1)).2.1) (fun _ hu => (hT _ (hs.trans hu.1)).2.2)
    hi (by rw [add_sub_cancel_left]; exact hj)

end Line

end Ejection
end Tidal

end ThreeBody.Space
