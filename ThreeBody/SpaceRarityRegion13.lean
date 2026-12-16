module

public import ThreeBody.SpaceRarityRegion12

/-! # Sign certificates on the transition diagram (13/15) -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

lemma cellexcluded58 : Band.Clear exterior ⟨2199023255552,2748779069440⟩ ⟨2362232012800,2452426326016⟩ ⟨23364622090240,24292335026176⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellexcluded59 : Band.Clear exterior ⟨2199023255552,2748779069440⟩ ⟨2362232012800,2407329169408⟩ ⟨24292335026176,24756191494144⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellexcluded60 : Band.Clear exterior ⟨2199023255552,2336462209024⟩ ⟨2362232012800,2407329169408⟩ ⟨24756191494144,25220047962112⟩ := by
  refine Band.checked
    (.x .leaf (.y .leaf (.z .leaf (.x .leaf (.y (.z .leaf (.y .leaf .leaf)) (.z .leaf (.y .leaf
      (.z .leaf .leaf)))))))) ?_
  decide +kernel

lemma cellexcluded61 : Band.Clear exterior ⟨2336462209024,2473901162496⟩ ⟨2362232012800,2407329169408⟩ ⟨24756191494144,25220047962112⟩ := by
  refine Band.checked
    (.x (.y (.z (.x (.y .leaf (.z .leaf (.x .leaf (.y .leaf (.z .leaf .leaf))))) (.y (.z (.x .leaf
      (.y .leaf .leaf)) (.y .leaf .leaf)) (.z .leaf (.y .leaf .leaf)))) (.x (.y (.z .leaf (.x
      .leaf .leaf)) (.z (.y .leaf .leaf) (.y .leaf .leaf))) (.y (.y .leaf .leaf) (.y .leaf
      .leaf)))) (.z .leaf (.x (.y (.z (.y .leaf .leaf) (.y .leaf .leaf)) (.z .leaf (.y .leaf
      .leaf))) (.y (.z (.y .leaf .leaf) .leaf) .leaf)))) (.y (.x (.z (.y (.z (.y .leaf .leaf) (.y
      .leaf .leaf)) (.z .leaf .leaf)) (.y (.z .leaf .leaf) .leaf)) .leaf) .leaf)) ?_
  decide +kernel

lemma cellexcluded62 : Band.Clear exterior ⟨2473901162496,2748779069440⟩ ⟨2362232012800,2407329169408⟩ ⟨24756191494144,25220047962112⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellexcluded63 : Band.Clear exterior ⟨2199023255552,2748779069440⟩ ⟨2407329169408,2452426326016⟩ ⟨24292335026176,25220047962112⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellexcluded64 : Band.Clear exterior ⟨2199023255552,2748779069440⟩ ⟨2452426326016,2542620639232⟩ ⟨23364622090240,25220047962112⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellexcluded65 : Band.Clear exterior ⟨2199023255552,2336462209024⟩ ⟨2362232012800,2407329169408⟩ ⟨25220047962112,26147760898048⟩ := by
  refine Band.checked
    (.z (.x .leaf (.y (.x .leaf (.z (.y .leaf (.z .leaf .leaf)) (.y .leaf .leaf))) (.z (.x (.y
      .leaf (.z .leaf (.y .leaf .leaf))) (.y (.y .leaf .leaf) (.y .leaf (.z .leaf .leaf)))) (.x
      (.y (.z .leaf .leaf) (.z .leaf .leaf)) (.y .leaf (.z .leaf .leaf)))))) (.x (.x .leaf (.y
      .leaf (.z (.y .leaf .leaf) (.y .leaf .leaf)))) (.y (.y .leaf (.z .leaf .leaf)) (.z (.y .leaf
      .leaf) (.y .leaf .leaf))))) ?_
  decide +kernel

lemma cellexcluded66 : Band.Clear exterior ⟨2199023255552,2267742732288⟩ ⟨2407329169408,2452426326016⟩ ⟨25220047962112,25683904430080⟩ := by
  refine Band.checked
    (.y (.x .leaf (.z (.y .leaf (.y .leaf .leaf)) (.y (.z .leaf .leaf) (.z (.y .leaf .leaf) (.y
      .leaf .leaf))))) (.z .leaf (.x (.y (.z .leaf (.x .leaf .leaf)) (.z .leaf (.y .leaf .leaf)))
      (.y (.z (.y .leaf .leaf) (.y .leaf .leaf)) (.z .leaf (.y .leaf .leaf)))))) ?_
  decide +kernel

lemma cellexcluded67 : Band.Clear exterior ⟨2267742732288,2336462209024⟩ ⟨2407329169408,2452426326016⟩ ⟨25220047962112,25683904430080⟩ := by
  refine Band.checked
    (.y (.z (.x (.y (.z (.y .leaf .leaf) (.y .leaf .leaf)) (.z .leaf (.y .leaf .leaf))) (.y (.z
      (.y .leaf .leaf) (.y .leaf .leaf)) (.z .leaf .leaf))) (.x (.y (.y .leaf .leaf) (.y .leaf
      .leaf)) (.y (.z .leaf .leaf) .leaf))) (.z .leaf (.x (.y (.z (.y .leaf .leaf) .leaf) .leaf)
      .leaf))) ?_
  decide +kernel

lemma cellexcluded68 : Band.Clear exterior ⟨2199023255552,2336462209024⟩ ⟨2407329169408,2452426326016⟩ ⟨25683904430080,26147760898048⟩ := by
  refine Band.checked
    (.x (.y (.z (.x (.y .leaf (.z .leaf .leaf)) (.y .leaf (.z .leaf .leaf))) (.y .leaf .leaf)) (.z
      (.x (.y (.y .leaf .leaf) (.y .leaf .leaf)) (.y (.z .leaf .leaf) (.y .leaf .leaf))) (.y .leaf
      .leaf))) (.x (.y (.z (.y .leaf .leaf) (.y .leaf .leaf)) (.z .leaf .leaf)) .leaf)) ?_
  decide +kernel

lemma cellexcluded69 : Band.Clear exterior ⟨2336462209024,2473901162496⟩ ⟨2362232012800,2452426326016⟩ ⟨25220047962112,26147760898048⟩ := by
  refine Band.checked
    (.y (.z (.x (.y (.z (.x (.y (.z .leaf .leaf) (.z .leaf .leaf)) (.y .leaf .leaf)) (.y .leaf
      .leaf)) (.x (.z (.y (.y .leaf .leaf) (.y .leaf .leaf)) (.y .leaf .leaf)) .leaf)) .leaf) (.x
      (.y (.y .leaf .leaf) .leaf) .leaf)) (.z (.z .leaf .leaf) .leaf)) ?_
  decide +kernel

lemma cellexcluded70 : Band.Clear exterior ⟨2199023255552,2473901162496⟩ ⟨2362232012800,2452426326016⟩ ⟨26147760898048,27075473833984⟩ := by
  refine Band.checked
    (.x (.y (.z (.x (.y (.z .leaf .leaf) (.y .leaf .leaf)) (.y (.z .leaf .leaf) (.z .leaf .leaf)))
      (.y .leaf .leaf)) (.z (.x (.y (.y .leaf .leaf) (.z (.y .leaf .leaf) .leaf)) .leaf) (.x (.y
      .leaf .leaf) .leaf))) (.y (.z .leaf .leaf) .leaf)) ?_
  decide +kernel

lemma cellexcluded71 : Band.Clear exterior ⟨2199023255552,2473901162496⟩ ⟨2452426326016,2542620639232⟩ ⟨25220047962112,27075473833984⟩ := by
  refine Band.checked
    (.x (.z (.y (.z .leaf (.x (.y (.z (.x (.y (.y .leaf (.z .leaf .leaf)) (.z .leaf (.y .leaf
      .leaf))) .leaf) (.x (.y (.z .leaf .leaf) .leaf) .leaf)) (.z .leaf .leaf)) .leaf)) .leaf) (.y
      (.z (.x (.y (.z .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) ?_
  decide +kernel

lemma cellexcluded72 : Band.Clear exterior ⟨2473901162496,2748779069440⟩ ⟨2362232012800,2542620639232⟩ ⟨25220047962112,27075473833984⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellexcluded73 : Band.Clear exterior ⟨2748779069440,3298534883328⟩ ⟨2181843386368,2542620639232⟩ ⟨23364622090240,27075473833984⟩ := by
  refine Band.checked
    (.y (.z (.x (.y (.x (.z (.y (.z (.x (.y (.z .leaf .leaf) (.y .leaf .leaf)) .leaf) (.y .leaf
      .leaf)) (.z .leaf .leaf)) (.z .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) ?_
  decide +kernel

lemma cellexcluded74 : Band.Clear exterior ⟨2199023255552,3298534883328⟩ ⟨2181843386368,2542620639232⟩ ⟨27075473833984,30786325577728⟩ := by
  refine Band.checked
    (.x (.y (.z (.x (.y (.z (.x (.y (.z .leaf .leaf) (.z .leaf .leaf)) (.y .leaf .leaf)) (.y .leaf
      .leaf)) (.z (.x (.y (.z .leaf .leaf) (.y .leaf .leaf)) (.y (.z .leaf .leaf) .leaf)) (.y
      .leaf .leaf))) (.y (.z (.y .leaf .leaf) .leaf) .leaf)) (.x (.y (.y .leaf .leaf) (.y .leaf
      .leaf)) .leaf)) (.z (.x (.y (.x (.z (.y (.y .leaf .leaf) (.z .leaf .leaf)) (.y .leaf .leaf))
      .leaf) .leaf) .leaf) .leaf)) .leaf) ?_
  decide +kernel

lemma cellexcluded75 : Band.Clear exterior ⟨3298534883328,4398046511104⟩ ⟨1821066133504,2542620639232⟩ ⟨23364622090240,30786325577728⟩ := by
  refine Band.checked
    (.y (.z (.x (.y (.z (.y .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) ?_
  decide +kernel

lemma cellexcluded76 : Band.Clear exterior ⟨0,4398046511104⟩ ⟨2542620639232,3985729650688⟩ ⟨1099511627776,15942918602752⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellexcluded77 : Band.Clear exterior ⟨0,4398046511104⟩ ⟨2542620639232,3264175144960⟩ ⟨15942918602752,23364622090240⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
