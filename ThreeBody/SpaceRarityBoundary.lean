module

public import ThreeBody.SpaceRarityChart

/-! # A 24-place rational bracket for the transition -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Cut
open ThreeBody.Space.RootSigns
def kt : ℚ := 2743/324
def qi : ℚ := 56368252798478494186805563/10^24
def qo : ℚ := 56368252798478494186805564/10^24
def splitAt : ℚ := 12186408043042117874821159/10^27
def check (a b : ℚ) := down (convertRow a b (Classify.base kt (11/qi))).1

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

theorem left_pass : check 0 splitAt=true := by decide +kernel
theorem right_pass : check splitAt (1/64)=true := by decide +kernel

lemma ordered : 56 < (qi:ℝ) ∧ (qi:ℝ)<qo ∧ (qo:ℝ)<57 := by
  norm_num [qi,qo]

theorem no_root {t : ℝ} (ht : 0≤t) (hu : t<stop) : F (11/qi) t<0 := by
  have hn : (Row.realize (Classify.base kt (11/qi))).eval t<0 := by
    by_cases hh : t<splitAt
    · exact negative_on left_pass (by simpa only [Rat.cast_zero] using ht) hh
    exact negative_on right_pass (not_lt.mp hh) (by simpa [stop] using hu)
  rw [Classify.base_eq,Locator.value] at hn
  simpa only [F,K,kt,Rat.cast_div,Rat.cast_ofNat] using hn

theorem good : 0<F (11/qo) splitAt := by
  norm_num [F,K,Locator.test,Locator.large,Locator.small,Locator.det,qo,splitAt]

end Cut

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
