module

public import ThreeBody.SpaceRarityRegion8

/-! # Sign certificates on the transition diagram (9/15) -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

lemma cellexcluded1 : Band.Clear exterior ⟨0,4398046511104⟩ ⟨1099511627776,2542620639232⟩ ⟨1099511627776,15942918602752⟩ := by
  refine Band.checked
    (.y (.x .leaf (.z .leaf (.x .leaf (.y (.z .leaf .leaf) (.z .leaf (.x (.y .leaf (.z .leaf
      .leaf)) (.y (.x .leaf (.z (.y .leaf .leaf) (.y .leaf .leaf))) (.z .leaf (.y (.y .leaf .leaf)
      .leaf))))))))) .leaf) ?_
  decide +kernel

lemma cellexcluded2 : Band.Clear exterior ⟨0,2199023255552⟩ ⟨1099511627776,1821066133504⟩ ⟨15942918602752,30786325577728⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellexcluded3 : Band.Clear exterior ⟨0,1099511627776⟩ ⟨1821066133504,2542620639232⟩ ⟨15942918602752,30786325577728⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellexcluded4 : Band.Clear exterior ⟨1099511627776,2199023255552⟩ ⟨1821066133504,2542620639232⟩ ⟨15942918602752,23364622090240⟩ := by
  refine Band.checked
    (.y .leaf (.y .leaf .leaf)) ?_
  decide +kernel

lemma cellexcluded5 : Band.Clear exterior ⟨1099511627776,2199023255552⟩ ⟨1821066133504,2181843386368⟩ ⟨23364622090240,30786325577728⟩ := by
  refine Band.checked
    (.z .leaf (.x .leaf (.y .leaf (.z .leaf (.x .leaf (.y .leaf (.z .leaf (.x .leaf .leaf))))))))
      ?_
  decide +kernel

lemma cellexcluded6 : Band.Clear exterior ⟨1099511627776,1649267441664⟩ ⟨2181843386368,2542620639232⟩ ⟨23364622090240,27075473833984⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellexcluded7 : Band.Clear exterior ⟨1649267441664,2199023255552⟩ ⟨2181843386368,2362232012800⟩ ⟨23364622090240,27075473833984⟩ := by
  refine Band.checked
    (.z .leaf (.x .leaf (.y .leaf (.z .leaf .leaf)))) ?_
  decide +kernel

lemma cellexcluded8 : Band.Clear exterior ⟨1649267441664,2199023255552⟩ ⟨2362232012800,2542620639232⟩ ⟨23364622090240,25220047962112⟩ := by
  refine Band.checked
    (.x .leaf (.y (.z .leaf .leaf) .leaf)) ?_
  decide +kernel

lemma cellexcluded9 : Band.Clear exterior ⟨1649267441664,1924145348608⟩ ⟨2362232012800,2542620639232⟩ ⟨25220047962112,27075473833984⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellexcluded10 : Band.Clear exterior ⟨1924145348608,2199023255552⟩ ⟨2362232012800,2452426326016⟩ ⟨25220047962112,27075473833984⟩ := by
  refine Band.checked
    (.x .leaf (.z (.y .leaf (.z .leaf (.x .leaf (.y .leaf (.x .leaf (.z (.z .leaf .leaf) (.y .leaf
      (.z .leaf .leaf)))))))) (.y (.x .leaf (.z (.y .leaf .leaf) (.y .leaf .leaf))) (.z (.x .leaf
      (.y (.x .leaf (.y .leaf .leaf)) (.z (.y .leaf .leaf) (.y .leaf .leaf)))) (.x (.y .leaf (.y
      .leaf .leaf)) (.y (.z .leaf .leaf) (.z .leaf .leaf))))))) ?_
  decide +kernel

lemma cellexcluded11 : Band.Clear exterior ⟨1924145348608,2199023255552⟩ ⟨2452426326016,2542620639232⟩ ⟨25220047962112,26147760898048⟩ := by
  refine Band.checked
    (.y (.x .leaf (.z .leaf (.x (.y .leaf (.z .leaf (.x .leaf (.y .leaf (.z .leaf (.y .leaf
      .leaf)))))) (.y (.z (.x .leaf (.y (.x .leaf (.z (.y .leaf .leaf) (.y .leaf .leaf))) (.z
      .leaf (.y .leaf .leaf)))) (.x (.y .leaf (.y .leaf .leaf)) (.y (.z .leaf .leaf) (.z .leaf
      .leaf)))) (.z .leaf (.x (.y (.y .leaf .leaf) (.y .leaf .leaf)) (.y (.y .leaf .leaf) (.z
      .leaf .leaf)))))))) .leaf) ?_
  decide +kernel

lemma cellexcluded12 : Band.Clear exterior ⟨1924145348608,2061584302080⟩ ⟨2452426326016,2542620639232⟩ ⟨26147760898048,27075473833984⟩ := by
  refine Band.checked
    (.y (.z .leaf (.x .leaf (.y .leaf (.z .leaf (.x .leaf .leaf))))) (.z (.x .leaf (.y (.z .leaf
      (.x .leaf (.y .leaf .leaf))) (.z .leaf (.x (.y .leaf (.z .leaf .leaf)) (.y (.z .leaf .leaf)
      (.z .leaf .leaf)))))) (.x (.y .leaf (.z .leaf (.y .leaf .leaf))) (.y (.z (.y .leaf .leaf)
      (.y .leaf .leaf)) (.z (.y .leaf .leaf) (.y .leaf .leaf)))))) ?_
  decide +kernel

lemma cellexcluded13 : Band.Clear exterior ⟨2061584302080,2199023255552⟩ ⟨2452426326016,2497523482624⟩ ⟨26147760898048,27075473833984⟩ := by
  refine Band.checked
    (.z (.x (.y (.x .leaf (.z .leaf (.y .leaf .leaf))) (.z (.x .leaf (.y (.z .leaf .leaf) (.z
      .leaf .leaf))) (.y .leaf .leaf))) (.y (.z (.y .leaf .leaf) (.y .leaf .leaf)) (.z (.y .leaf
      (.z .leaf .leaf)) (.y .leaf .leaf)))) (.x (.y (.y .leaf .leaf) (.y .leaf .leaf)) (.y (.z
      .leaf .leaf) (.y .leaf .leaf)))) ?_
  decide +kernel

lemma cellexcluded14 : Band.Clear exterior ⟨2061584302080,2199023255552⟩ ⟨2497523482624,2542620639232⟩ ⟨26147760898048,27075473833984⟩ := by
  refine Band.checked
    (.z (.x (.y (.z (.x (.y (.z .leaf .leaf) (.z .leaf .leaf)) (.y (.z .leaf .leaf) (.z .leaf
      .leaf))) (.y .leaf .leaf)) (.z .leaf (.x (.y .leaf (.z .leaf .leaf)) .leaf))) (.y (.z (.x
      (.y (.z .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) (.x (.y (.z (.y .leaf .leaf) .leaf) (.z
      (.y .leaf .leaf) .leaf)) .leaf)) ?_
  decide +kernel

lemma cellexcluded15 : Band.Clear exterior ⟨1099511627776,1649267441664⟩ ⟨2181843386368,2542620639232⟩ ⟨27075473833984,30786325577728⟩ := by
  refine Band.checked
    (.y .leaf (.z .leaf .leaf)) ?_
  decide +kernel

lemma cellexcluded16 : Band.Clear exterior ⟨1649267441664,2199023255552⟩ ⟨2181843386368,2362232012800⟩ ⟨27075473833984,30786325577728⟩ := by
  refine Band.checked
    (.z (.x .leaf (.y (.z .leaf (.x .leaf (.y .leaf .leaf))) (.z (.x .leaf (.y .leaf (.x .leaf (.y
      .leaf .leaf)))) (.x .leaf (.y .leaf (.z .leaf .leaf)))))) (.x (.y .leaf (.z .leaf (.y .leaf
      .leaf))) (.y (.z (.y .leaf .leaf) (.y .leaf .leaf)) (.z (.y .leaf .leaf) (.y .leaf
      .leaf))))) ?_
  decide +kernel

lemma cellexcluded17 : Band.Clear exterior ⟨1649267441664,1924145348608⟩ ⟨2362232012800,2542620639232⟩ ⟨27075473833984,28930899705856⟩ := by
  refine Band.checked
    (.x .leaf (.y .leaf (.z (.y .leaf (.z .leaf (.y .leaf .leaf))) (.y (.z .leaf .leaf) (.y .leaf
      .leaf))))) ?_
  decide +kernel

lemma cellexcluded18 : Band.Clear exterior ⟨1924145348608,2199023255552⟩ ⟨2362232012800,2452426326016⟩ ⟨27075473833984,28930899705856⟩ := by
  refine Band.checked
    (.z (.x (.y .leaf (.z .leaf (.y .leaf .leaf))) (.y (.z (.y .leaf .leaf) (.y .leaf .leaf)) (.z
      (.y .leaf .leaf) (.y .leaf .leaf)))) (.x (.y (.y .leaf .leaf) (.y .leaf .leaf)) (.y (.z
      .leaf .leaf) (.z .leaf .leaf)))) ?_
  decide +kernel

lemma cellexcluded19 : Band.Clear exterior ⟨1924145348608,2199023255552⟩ ⟨2452426326016,2542620639232⟩ ⟨27075473833984,28930899705856⟩ := by
  refine Band.checked
    (.z (.x (.y (.z (.x .leaf (.y .leaf (.z .leaf .leaf))) (.y .leaf .leaf)) (.z (.x (.y (.z .leaf
      .leaf) (.z .leaf .leaf)) (.y (.z .leaf .leaf) (.z .leaf .leaf))) (.y .leaf .leaf))) (.y (.z
      (.y .leaf .leaf) (.y .leaf .leaf)) (.z (.x (.y (.z .leaf .leaf) .leaf) .leaf) .leaf))) (.x
      (.y (.y .leaf .leaf) (.y .leaf .leaf)) (.y (.z .leaf .leaf) .leaf))) ?_
  decide +kernel

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
