module

public import ThreeBody.SpaceRarityPairReports

/-! # Exact degrees for every mass ratio at the unique critical split -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Critical
open IntermediateField
variable {q x : ℝ}

/-- In units of the combined lighter mass, the masses are q, x, 1-x.
Each pairwise ratio gives exactly the same extension as x. -/
theorem all_pairs (h : Optimal q x) :
    Reads (q/x) ℚ⟮x⟯ 802 ∧ Reads (x/q) ℚ⟮x⟯ 802 ∧
    Reads (q/(1-x)) ℚ⟮x⟯ 802 ∧ Reads ((1-x)/q) ℚ⟮x⟯ 802 ∧
    Reads (x/(1-x)) ℚ⟮x⟯ 802 ∧ Reads ((1-x)/x) ℚ⟮x⟯ 802 := by
  have ha : Reads (q/x) ℚ⟮x⟯ 802 := by
    simpa [Mix.eval] using Mix.full h ⟨1,0,0⟩ ⟨0,1,0⟩
      (by simp [Mix.nonzero]) (by simp [Mix.proportional]) (by simp [Mix.symmetric])
  have hb : Reads (q/(1-x)) ℚ⟮x⟯ 802 := by
    simpa [Mix.eval] using Mix.full h ⟨1,0,0⟩ ⟨0,0,1⟩
      (by simp [Mix.nonzero]) (by simp [Mix.proportional]) (by simp [Mix.symmetric])
  have hc : Reads (x/(1-x)) ℚ⟮x⟯ 802 := by
    simpa [Mix.eval] using Mix.full h ⟨0,1,0⟩ ⟨0,0,1⟩
      (by simp [Mix.nonzero]) (by simp [Mix.proportional]) (by simp [Mix.symmetric])
  exact ⟨ha, by simpa only [inv_div] using ha.reciprocal,
    hb, by simpa only [inv_div] using hb.reciprocal,
    hc, by simpa only [inv_div] using hc.reciprocal⟩

/-- Individual masses as fractions of the total. -/
theorem fractions (h : Optimal q x) :
    Reads (q/(q+1)) ℚ⟮q⟯ 401 ∧
    Reads (x/(q+1)) ℚ⟮x⟯ 802 ∧ Reads ((1-x)/(q+1)) ℚ⟮x⟯ 802 := by
  have ha : (⟨1,1,1⟩ : Mix).eval q x = q+1 := by
    simp only [Mix.eval, Rat.cast_one]
    ring
  have hs : (⟨1,1,1⟩ : Mix).nonzero := by simp [Mix.nonzero]
  refine ⟨?_,?_,?_⟩
  · have hh := Mix.base_case (m:=⟨1,0,0⟩) h hs
      (by simp [Mix.proportional]) (by simp [Mix.symmetric])
    rw [ha] at hh
    simpa [Mix.eval] using reads_of_eq hh (base_rank h) (by decide)
  · have hh := Mix.full h ⟨0,1,0⟩ _ hs
      (by simp [Mix.proportional]) (by simp [Mix.symmetric])
    rw [ha] at hh
    simpa [Mix.eval] using hh
  · have hh := Mix.full h ⟨0,0,1⟩ _ hs
      (by simp [Mix.proportional]) (by simp [Mix.symmetric])
    rw [ha] at hh
    simpa [Mix.eval] using hh

end Critical

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
