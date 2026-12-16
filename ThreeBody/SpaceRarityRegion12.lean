module

public import ThreeBody.SpaceRarityRegion11

/-! # Sign certificates on the transition diagram (12/15) -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

lemma cellexcluded47 : Band.Clear exterior ⟨2611340115968,2748779069440⟩ ⟨2181843386368,2226940542976⟩ ⟨23364622090240,24292335026176⟩ := by
  refine Band.checked
    (.z (.x (.y .leaf (.z .leaf .leaf)) (.y (.y .leaf (.z .leaf .leaf)) (.z (.y .leaf .leaf) (.y
      .leaf .leaf)))) (.x (.y (.z .leaf .leaf) (.y .leaf .leaf)) (.y (.z .leaf .leaf) (.z .leaf
      .leaf)))) ?_
  decide +kernel

lemma cellexcluded48 : Band.Clear exterior ⟨2611340115968,2748779069440⟩ ⟨2226940542976,2272037699584⟩ ⟨23364622090240,24292335026176⟩ := by
  refine Band.checked
    (.z (.x (.y (.z (.x .leaf (.y .leaf (.z .leaf .leaf))) (.x .leaf (.y .leaf .leaf))) (.z .leaf
      (.x (.y (.y .leaf .leaf) (.z .leaf (.y .leaf .leaf))) (.y (.z .leaf .leaf) (.z .leaf
      .leaf))))) (.y (.z (.x (.y (.z .leaf .leaf) (.z .leaf .leaf)) (.y .leaf .leaf)) (.y .leaf
      .leaf)) (.z .leaf (.y .leaf .leaf)))) (.x (.y (.z (.y .leaf .leaf) (.y .leaf .leaf)) (.z (.y
      .leaf (.z .leaf .leaf)) (.y .leaf .leaf))) (.y (.y .leaf .leaf) .leaf))) ?_
  decide +kernel

lemma cellexcluded49 : Band.Clear exterior ⟨2473901162496,2748779069440⟩ ⟨2181843386368,2272037699584⟩ ⟨24292335026176,25220047962112⟩ := by
  refine Band.checked
    (.x (.y (.x .leaf (.z (.y .leaf (.z .leaf .leaf)) (.y .leaf .leaf))) (.z (.x (.y .leaf (.z
      .leaf (.x .leaf .leaf))) (.y (.y .leaf .leaf) (.y .leaf (.z .leaf .leaf)))) (.x (.y (.z
      .leaf .leaf) (.y .leaf .leaf)) (.y .leaf (.z .leaf .leaf))))) (.y (.z (.y .leaf .leaf) (.y
      .leaf .leaf)) (.z (.x (.y (.z .leaf .leaf) (.y .leaf .leaf)) .leaf) (.y .leaf .leaf)))) ?_
  decide +kernel

lemma cellexcluded50 : Band.Clear exterior ⟨2473901162496,2748779069440⟩ ⟨2272037699584,2362232012800⟩ ⟨23364622090240,24292335026176⟩ := by
  refine Band.checked
    (.y (.z .leaf (.x (.x (.y (.z .leaf .leaf) (.z .leaf (.x .leaf (.y (.x .leaf (.z (.y .leaf
      .leaf) (.y .leaf .leaf))) (.z .leaf (.y .leaf .leaf)))))) (.y (.z (.x (.y .leaf (.z .leaf
      (.y .leaf .leaf))) (.y (.y .leaf .leaf) (.z .leaf (.y .leaf .leaf)))) (.x (.y (.z .leaf
      .leaf) (.y .leaf .leaf)) (.y .leaf (.z .leaf .leaf)))) (.z .leaf (.x (.y (.y .leaf .leaf)
      (.z .leaf (.y .leaf .leaf))) (.y (.z .leaf .leaf) .leaf))))) (.x (.y (.x (.z (.y (.z .leaf
      .leaf) (.z .leaf .leaf)) (.y .leaf .leaf)) .leaf) .leaf) .leaf))) .leaf) ?_
  decide +kernel

lemma cellexcluded51 : Band.Clear exterior ⟨2473901162496,2611340115968⟩ ⟨2272037699584,2317134856192⟩ ⟨24292335026176,25220047962112⟩ := by
  refine Band.checked
    (.z (.x (.y (.z (.x .leaf (.y .leaf (.z .leaf .leaf))) (.y .leaf .leaf)) (.z (.x (.y .leaf (.x
      .leaf (.y .leaf .leaf))) (.y (.z .leaf .leaf) (.y .leaf .leaf))) (.y .leaf (.z .leaf
      .leaf)))) (.y (.z (.y .leaf .leaf) (.y .leaf .leaf)) (.x (.z (.y .leaf (.z .leaf .leaf)) (.y
      .leaf .leaf)) .leaf))) (.x (.y (.y .leaf .leaf) (.y .leaf (.z .leaf .leaf))) (.y (.z .leaf
      .leaf) .leaf))) ?_
  decide +kernel

lemma cellexcluded52 : Band.Clear exterior ⟨2473901162496,2611340115968⟩ ⟨2317134856192,2362232012800⟩ ⟨24292335026176,25220047962112⟩ := by
  refine Band.checked
    (.z (.x (.y (.z (.x (.y (.z (.y .leaf .leaf) (.y .leaf .leaf)) (.z .leaf (.y .leaf .leaf)))
      (.y (.z (.y .leaf .leaf) .leaf) (.z .leaf .leaf))) (.x (.y (.z .leaf .leaf) (.y .leaf
      .leaf)) (.y (.z .leaf .leaf) .leaf))) (.z .leaf (.x (.y (.y .leaf .leaf) .leaf) .leaf)))
      .leaf) (.x (.y (.x (.z (.y .leaf .leaf) (.y .leaf .leaf)) .leaf) .leaf) .leaf)) ?_
  decide +kernel

lemma cellexcluded53 : Band.Clear exterior ⟨2611340115968,2748779069440⟩ ⟨2272037699584,2362232012800⟩ ⟨24292335026176,25220047962112⟩ := by
  refine Band.checked
    (.z .leaf .leaf) ?_
  decide +kernel

lemma cellexcluded54 : Band.Clear exterior ⟨2199023255552,2473901162496⟩ ⟨2181843386368,2272037699584⟩ ⟨25220047962112,27075473833984⟩ := by
  refine Band.checked
    (.z (.x .leaf (.y .leaf (.x .leaf (.z (.y .leaf (.z .leaf .leaf)) (.y .leaf .leaf))))) (.x (.y
      .leaf .leaf) (.y (.y .leaf .leaf) (.y .leaf .leaf)))) ?_
  decide +kernel

lemma cellexcluded55 : Band.Clear exterior ⟨2199023255552,2473901162496⟩ ⟨2272037699584,2362232012800⟩ ⟨25220047962112,26147760898048⟩ := by
  refine Band.checked
    (.x (.y .leaf (.x .leaf (.z (.z .leaf .leaf) (.y (.z .leaf .leaf) (.y .leaf .leaf))))) (.y (.z
      (.x (.y .leaf (.z .leaf .leaf)) (.y (.z .leaf .leaf) (.y .leaf .leaf))) (.y .leaf (.z .leaf
      .leaf))) (.z (.x (.y (.z (.y .leaf .leaf) (.x .leaf .leaf)) (.z (.y .leaf .leaf) (.y .leaf
      .leaf))) (.y (.y .leaf .leaf) (.x (.y .leaf (.z .leaf .leaf)) .leaf))) (.x (.y (.z .leaf
      .leaf) (.z .leaf .leaf)) (.y .leaf .leaf))))) ?_
  decide +kernel

lemma cellexcluded56 : Band.Clear exterior ⟨2199023255552,2473901162496⟩ ⟨2272037699584,2362232012800⟩ ⟨26147760898048,27075473833984⟩ := by
  refine Band.checked
    (.x (.y (.x .leaf (.z (.y .leaf .leaf) (.y .leaf .leaf))) (.z (.x (.y .leaf (.z .leaf .leaf))
      (.y .leaf .leaf)) (.y .leaf .leaf))) (.y (.y .leaf (.z .leaf .leaf)) (.x (.z (.y .leaf
      .leaf) (.y .leaf .leaf)) .leaf))) ?_
  decide +kernel

lemma cellexcluded57 : Band.Clear exterior ⟨2473901162496,2748779069440⟩ ⟨2181843386368,2362232012800⟩ ⟨25220047962112,27075473833984⟩ := by
  refine Band.checked
    (.y (.z (.x (.y (.y .leaf (.z .leaf .leaf)) (.z (.y .leaf .leaf) (.y .leaf .leaf))) (.y (.z
      .leaf .leaf) .leaf)) (.x (.y (.z .leaf .leaf) (.z .leaf .leaf)) .leaf)) (.x (.z (.y (.x (.z
      (.y .leaf (.z .leaf .leaf)) (.y .leaf .leaf)) .leaf) (.z .leaf .leaf)) (.y .leaf .leaf))
      .leaf)) ?_
  decide +kernel

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
