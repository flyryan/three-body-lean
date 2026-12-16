module

public import ThreeBody.SpaceRarityRegion10

/-! # Sign certificates on the transition diagram (11/15) -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

lemma cellexcluded33 : Band.Clear exterior ⟨3298534883328,4398046511104⟩ ⟨1821066133504,2181843386368⟩ ⟨15942918602752,19653770346496⟩ := by
  refine Band.checked
    (.y (.x (.z (.y (.x .leaf (.z .leaf (.x (.y (.z .leaf .leaf) (.y .leaf .leaf)) (.y .leaf (.z
      .leaf .leaf))))) .leaf) (.x (.y (.x .leaf (.z (.y .leaf (.z .leaf .leaf)) (.y .leaf .leaf)))
      (.y (.y (.z (.x .leaf (.z .leaf .leaf)) (.x .leaf .leaf)) .leaf) .leaf)) (.y (.z (.y .leaf
      (.z .leaf .leaf)) (.y .leaf .leaf)) (.x (.y (.z (.y .leaf .leaf) .leaf) .leaf) .leaf)))) (.x
      (.z (.y (.z .leaf (.y .leaf .leaf)) .leaf) (.z .leaf .leaf)) .leaf)) .leaf) ?_
  decide +kernel

lemma cellexcluded34 : Band.Clear exterior ⟨3298534883328,4398046511104⟩ ⟨1821066133504,2181843386368⟩ ⟨19653770346496,23364622090240⟩ := by
  refine Band.checked
    (.x (.y (.z (.x (.y (.z (.y .leaf .leaf) (.y .leaf .leaf)) (.z (.x (.y (.z .leaf .leaf) (.z
      .leaf .leaf)) (.y .leaf (.z .leaf .leaf))) (.y .leaf (.x .leaf .leaf)))) (.y (.y .leaf
      .leaf) .leaf)) (.x (.y (.z .leaf .leaf) (.z (.y .leaf .leaf) .leaf)) (.y .leaf .leaf))) (.x
      (.z (.y (.z .leaf (.x (.y (.y .leaf .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf)) .leaf) ?_
  decide +kernel

lemma cellexcluded35 : Band.Clear exterior ⟨3298534883328,4398046511104⟩ ⟨2181843386368,2542620639232⟩ ⟨15942918602752,23364622090240⟩ := by
  refine Band.checked
    (.z .leaf .leaf) ?_
  decide +kernel

lemma cellexcluded36 : Band.Clear exterior ⟨2199023255552,2748779069440⟩ ⟨1821066133504,2181843386368⟩ ⟨23364622090240,27075473833984⟩ := by
  refine Band.checked
    (.y (.z .leaf (.x .leaf (.y .leaf (.z .leaf (.x .leaf .leaf))))) (.z (.x .leaf (.y (.z .leaf
      (.x .leaf .leaf)) (.z (.x .leaf (.y .leaf (.x .leaf (.z (.y .leaf (.z .leaf .leaf)) (.y
      .leaf .leaf))))) (.x .leaf (.y (.y .leaf .leaf) (.z (.y .leaf .leaf) (.y .leaf .leaf)))))))
      (.x (.y .leaf (.z .leaf (.x .leaf (.y .leaf (.z .leaf .leaf))))) (.y (.z (.x .leaf (.y .leaf
      .leaf)) (.y .leaf .leaf)) (.z (.x (.y (.z .leaf .leaf) (.y .leaf .leaf)) (.y .leaf (.z .leaf
      .leaf))) (.y .leaf .leaf)))))) ?_
  decide +kernel

lemma cellexcluded37 : Band.Clear exterior ⟨2748779069440,3298534883328⟩ ⟨1821066133504,2001454759936⟩ ⟨23364622090240,27075473833984⟩ := by
  refine Band.checked
    (.z (.x (.y (.z .leaf .leaf) (.z (.x .leaf (.y .leaf .leaf)) (.y .leaf .leaf))) (.y (.z .leaf
      .leaf) (.y .leaf .leaf))) (.x (.y (.z .leaf .leaf) (.y .leaf .leaf)) (.y .leaf .leaf))) ?_
  decide +kernel

lemma cellexcluded38 : Band.Clear exterior ⟨2748779069440,3298534883328⟩ ⟨2001454759936,2181843386368⟩ ⟨23364622090240,27075473833984⟩ := by
  refine Band.checked
    (.z (.x (.y (.z (.x (.y .leaf (.y .leaf .leaf)) (.y .leaf (.z .leaf .leaf))) (.y .leaf .leaf))
      (.z (.x (.y (.z (.y .leaf .leaf) (.y .leaf .leaf)) (.z (.y .leaf (.z .leaf .leaf)) (.y .leaf
      .leaf))) (.y (.y .leaf .leaf) (.z .leaf .leaf))) (.x (.y (.z .leaf .leaf) (.y .leaf .leaf))
      (.y .leaf .leaf)))) (.y (.x (.z (.y .leaf .leaf) (.y .leaf .leaf)) .leaf) .leaf)) (.x (.y
      (.y .leaf .leaf) (.z (.y .leaf .leaf) .leaf)) .leaf)) ?_
  decide +kernel

lemma cellexcluded39 : Band.Clear exterior ⟨2199023255552,3298534883328⟩ ⟨1821066133504,2181843386368⟩ ⟨27075473833984,30786325577728⟩ := by
  refine Band.checked
    (.x (.y (.z (.x .leaf (.y (.z .leaf .leaf) (.z .leaf .leaf))) (.x (.y .leaf (.z .leaf .leaf))
      (.y .leaf .leaf))) (.z (.x (.y (.z .leaf (.x .leaf .leaf)) (.z (.x .leaf (.y .leaf .leaf))
      (.y .leaf .leaf))) (.y (.y .leaf .leaf) (.y .leaf .leaf))) (.x (.y (.z .leaf .leaf) (.y
      .leaf .leaf)) (.y .leaf .leaf)))) (.y (.z (.y .leaf .leaf) (.y .leaf .leaf)) (.z (.y .leaf
      .leaf) .leaf))) ?_
  decide +kernel

lemma cellexcluded40 : Band.Clear exterior ⟨2199023255552,2473901162496⟩ ⟨2181843386368,2272037699584⟩ ⟨23364622090240,25220047962112⟩ := by
  refine Band.checked
    (.z .leaf .leaf) ?_
  decide +kernel

lemma cellexcluded41 : Band.Clear exterior ⟨2199023255552,2473901162496⟩ ⟨2272037699584,2362232012800⟩ ⟨23364622090240,24292335026176⟩ := by
  refine Band.checked
    (.y .leaf .leaf) ?_
  decide +kernel

lemma cellexcluded42 : Band.Clear exterior ⟨2199023255552,2336462209024⟩ ⟨2272037699584,2362232012800⟩ ⟨24292335026176,25220047962112⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellexcluded43 : Band.Clear exterior ⟨2336462209024,2473901162496⟩ ⟨2272037699584,2317134856192⟩ ⟨24292335026176,25220047962112⟩ := by
  refine Band.checked
    (.x .leaf (.z (.y .leaf (.z .leaf .leaf)) (.y (.z .leaf (.y .leaf .leaf)) (.z (.x .leaf (.y
      .leaf .leaf)) (.y .leaf .leaf))))) ?_
  decide +kernel

lemma cellexcluded44 : Band.Clear exterior ⟨2336462209024,2473901162496⟩ ⟨2317134856192,2362232012800⟩ ⟨24292335026176,24756191494144⟩ := by
  refine Band.checked
    (.x (.z .leaf .leaf) (.y (.z (.x .leaf (.y .leaf (.z .leaf (.x .leaf (.y .leaf .leaf))))) (.x
      .leaf (.y (.y .leaf .leaf) (.y .leaf (.z .leaf .leaf))))) (.z .leaf (.x (.y (.z .leaf (.y
      .leaf .leaf)) (.z .leaf (.y .leaf .leaf))) (.y (.z (.y .leaf .leaf) (.y .leaf .leaf)) (.z
      .leaf (.y .leaf .leaf))))))) ?_
  decide +kernel

lemma cellexcluded45 : Band.Clear exterior ⟨2336462209024,2473901162496⟩ ⟨2317134856192,2362232012800⟩ ⟨24756191494144,25220047962112⟩ := by
  refine Band.checked
    (.x (.y (.z .leaf .leaf) (.z (.x .leaf (.y .leaf (.z .leaf (.y .leaf .leaf)))) (.x .leaf (.y
      (.z .leaf .leaf) (.z .leaf .leaf))))) (.y (.z (.x (.y .leaf (.z .leaf .leaf)) (.y .leaf (.z
      .leaf .leaf))) (.y .leaf .leaf)) (.z (.x (.y (.y .leaf .leaf) (.y .leaf (.z .leaf .leaf)))
      (.y (.z .leaf .leaf) (.y .leaf .leaf))) (.y .leaf (.z .leaf .leaf))))) ?_
  decide +kernel

lemma cellexcluded46 : Band.Clear exterior ⟨2473901162496,2611340115968⟩ ⟨2181843386368,2272037699584⟩ ⟨23364622090240,24292335026176⟩ := by
  refine Band.checked
    (.y .leaf (.x .leaf (.z (.y .leaf (.z .leaf .leaf)) (.y (.z .leaf (.x .leaf .leaf)) (.z (.x
      .leaf (.y .leaf (.y .leaf .leaf))) (.x .leaf (.y .leaf .leaf))))))) ?_
  decide +kernel

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
