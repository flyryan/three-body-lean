module

public import ThreeBody.SpaceRarityQuick

/-! # Checking the two rational endpoints at forty decimal places -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Cut

def front : ℚ := 563682527984784941868055636391015431547624/10^40
def back : ℚ := 563682527984784941868055636391015431547625/10^40

set_option maxHeartbeats 1000000
set_option maxRecDepth 3500

theorem digits : quick front=16 ∧ quick back=18 := by decide +kernel

theorem precision {d a b c : ℝ} (h : Diagram d a b c) :
    (front:ℝ)<d ∧ d<(back:ℝ) := by
  have he : quick front≠18 := by rw [digits.1]; decide
  exact ⟨(le_of_not_gt (mt (test h front).mpr he)).lt_of_ne (h.irrational front).1.symm,
    (test h back).mp digits.2⟩

end Cut

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
