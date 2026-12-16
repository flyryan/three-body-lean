module

public import ThreeBody.SpaceRarityDiscData

/-! # An explicit polynomial for the first transition -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Cut
open Place.Strip

namespace Certificate

set_option maxHeartbeats 1200000 in
lemma value (t r : ℝ) :
    surface t r test_rows=(688747536/15625)*F r t := by
  simp only [test_rows,surface,Place.Strip.evaluate,F,K,Locator.test,Locator.large,Locator.small,
    Locator.det]
  push_cast
  ring

lemma slope (t r : ℝ) :
    HasDerivAt (fun x => surface x r test_rows)
      (surface t r (diff test_rows.tail)) t := by
  unfold test_rows
  exact surface_deriv _ _ _ _

lemma left_factor {r : ℝ} (hr : 0<r) : 0<Place.Strip.evaluate r multiplier := by
  simp only [multiplier,Place.Strip.evaluate]
  push_cast
  positivity

lemma isolate {t r : ℝ} (hr : 0<r) (h : F r t=0) (hm : IsLocalMax (F r) t) :
    Place.Strip.evaluate r transition=0 := by
  have he : surface t r test_rows=0 := by rw [value,h,mul_zero]
  have hmax : IsLocalMax (fun x => surface x r test_rows) t := by
    filter_upwards [hm] with x hx
    rw [value,value]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  have hs := hmax.hasDerivAt_eq_zero (slope _ _)
  have ha := identity_ok valid he hs
  rw [evaluate_prod,evaluate_times,Int.cast_neg,Int.cast_one,neg_one_mul] at ha
  exact (mul_eq_zero.mp ha).resolve_left (neg_ne_zero.mpr (left_factor hr).ne')

end Certificate

/-- An explicit integer polynomial of degree 29 annihilates the offset.
The sign of the discarded multiplier is strict at every positive offset. -/
theorem Break.algebraic {r : ℝ} (h : Break r) : Place.Strip.evaluate r Certificate.transition=0 := by
  obtain ⟨t,_,he,hm⟩ := h.double
  exact Certificate.isolate h.positive he hm

end Cut

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
