module

public import ThreeBody.SpaceFlyoutGrowth

/-! # An escape dichotomy for every negative-energy flight -/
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

lemma cubic (H : Physical M e f t) (h : Short M e L) :
    (separation (f t)-3*L)^3 ≤ Detection.height (distance M L f t)^2 := by
  have hs := h.span H
  rcases le_total (separation (f t)) (3*L) with hd|hd
  · exact (Odd.pow_nonpos (by decide : Odd 3) (sub_nonpos.mpr hd)).trans (sq_nonneg _)
  by_cases hb : gap M L (f t) ≤ 0
  · rw [max_eq_left hb] at hs
    have he : separation (f t) = 3*L := by linarith only [hs,hd]
    rw [he,sub_self,zero_pow (by decide : 3 ≠ 0)]
    exact sq_nonneg _
  have hp := lt_of_not_ge hb
  rw [max_eq_right hp.le] at hs
  have hv : separation (f t)-3*L ≤ distance M L f t := by unfold distance; linarith only [hs]
  apply (pow_le_pow_left₀ (sub_nonneg.mpr hd) hv 3).trans
  rw [distance,Detection.height,mul_pow,Real.sq_sqrt hp.le]
  exact le_of_eq (by ring)

variable (H : Journey M e D f) (h : Short M e L)
include H h

theorem observed_iff :
    Ejected D f ↔ ∃ t ∈ D, Signal M L f t := by
  refine ⟨fun i => (i.faster H.toFlight h).observation H.toFlight h,?_⟩
  rintro ⟨t,ht,i⟩
  exact i.escape H h ht

theorem eventual_iff :
    Ejected D f ↔ ∀ᶠ t in atTop, t ∈ D ∧ Signal M L f t := by
  refine ⟨fun i => ?_,fun he => (observed_iff H h).mpr he.exists⟩
  obtain ⟨T,ht,hi⟩ := (observed_iff H h).mp i
  obtain ⟨v,_,hy⟩ := hi.exit H h ht
  filter_upwards [eventually_ge_atTop T] with t ha
  exact ⟨hy.future ha,hy.signal ha⟩

theorem integer_iff :
    Ejected D f ↔ ∃ n : ℕ, (n:ℝ) ∈ D ∧ Signal M L f n := by
  refine ⟨fun i => ?_,?_⟩
  · exact (tendsto_natCast_atTop_atTop.eventually ((eventual_iff H h).mp i)).exists
  rintro ⟨n,hn,hi⟩
  exact hi.escape H h hn

theorem faster_iff :
    Ejected D f ↔ Faster M L D f := by
  refine ⟨fun i => i.faster H.toFlight h,fun i => ?_⟩
  exact (observed_iff H h).mpr (i.observation H.toFlight h)

lemma ceiling (i : ¬ Ejected D f) (hs : s ∈ D) (ht : t ∈ D) (hst : s ≤ t) :
    Detection.height (distance M L f t) ≤
      Detection.height (distance M L f s) + Detection.slope M*(t-s) := by
  rcases hst.eq_or_lt with rfl|hlt
  · simp
  exact le_of_not_gt fun hfast =>
    i ((faster_iff H h).mpr ⟨s,hs,t,ht,hlt,hfast⟩)

/-- Absent linear escape, the leading coefficient of the cubic
envelope is precisely (9/2) G times the total mass. Valid at contacts. -/
theorem envelope (i : ¬ Ejected D f) (hs : s ∈ D) (ht : t ∈ D) (hst : s ≤ t) :
    (separation (f t)-3*L)^3 ≤
      (Detection.height (distance M L f s) + Detection.slope M*(t-s))^2 :=
  (cubic (H.laws t ht) h).trans
    (pow_le_pow_left₀ (Detection.height_nonneg _) (ceiling H h i hs ht hst) 2)

end Ejection
end Tidal

end ThreeBody.Space
