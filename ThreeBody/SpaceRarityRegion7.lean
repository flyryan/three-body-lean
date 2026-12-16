module

public import ThreeBody.SpaceRarityRegion6

/-! # Sign certificates on the transition diagram (7/15) -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

lemma cellbeyond16 : Band.Clear spanHigh ⟨549755813888,687194767360⟩ ⟨3805341024256,3985729650688⟩ ⟨6665789243392,8521215115264⟩ := by
  refine Band.checked
    (.y (.z (.y .leaf (.x (.z .leaf .leaf) .leaf)) (.y .leaf (.x .leaf .leaf))) (.x (.z (.y (.z
      (.x (.y .leaf .leaf) .leaf) (.x (.y .leaf .leaf) .leaf)) (.y (.x (.z .leaf .leaf) .leaf)
      .leaf)) (.y (.z (.x (.y .leaf .leaf) .leaf) (.x (.y .leaf .leaf) .leaf)) (.y (.z (.z .leaf
      .leaf) .leaf) .leaf))) .leaf)) ?_
  decide +kernel

lemma cellbeyond17 : Band.Clear spanHigh ⟨687194767360,824633720832⟩ ⟨3805341024256,3985729650688⟩ ⟨4810363371520,8521215115264⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellbeyond18 : Band.Clear spanHigh ⟨824633720832,1099511627776⟩ ⟨3805341024256,3985729650688⟩ ⟨4810363371520,8521215115264⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellbeyond19 : Band.Clear spanHigh ⟨1099511627776,2199023255552⟩ ⟨3264175144960,3985729650688⟩ ⟨1099511627776,8521215115264⟩ := by
  refine Band.checked
    (.y (.x (.z (.y (.z .leaf (.y .leaf .leaf)) .leaf) (.y (.x (.y .leaf (.z .leaf .leaf)) .leaf)
      .leaf)) .leaf) .leaf) ?_
  decide +kernel

lemma cellbeyond20 : Band.Clear spanHigh ⟨0,1099511627776⟩ ⟨3264175144960,3624952397824⟩ ⟨8521215115264,15942918602752⟩ := by
  refine Band.checked
    (.x .leaf (.z (.y .leaf (.x .leaf (.y .leaf (.x .leaf .leaf)))) (.y .leaf (.x .leaf (.y (.z
      .leaf .leaf) .leaf))))) ?_
  decide +kernel

lemma cellbeyond21 : Band.Clear spanHigh ⟨0,549755813888⟩ ⟨3624952397824,3985729650688⟩ ⟨8521215115264,12232066859008⟩ := by
  refine Band.checked
    (.y .leaf (.x .leaf (.z (.y .leaf (.x .leaf (.z (.y .leaf (.z .leaf .leaf)) (.y .leaf
      .leaf)))) (.y .leaf (.x .leaf (.y .leaf (.z .leaf .leaf))))))) ?_
  decide +kernel

lemma cellbeyond22 : Band.Clear spanHigh ⟨549755813888,1099511627776⟩ ⟨3624952397824,3985729650688⟩ ⟨8521215115264,12232066859008⟩ := by
  refine Band.checked
    (.x (.y (.z (.y .leaf (.x .leaf (.y .leaf (.z .leaf .leaf)))) (.y .leaf (.x .leaf (.y .leaf
      .leaf)))) (.x (.z (.y (.z (.y .leaf (.x .leaf .leaf)) (.y .leaf (.x .leaf .leaf))) (.x (.z
      (.y (.z (.y .leaf .leaf) (.y .leaf .leaf)) (.y (.z .leaf .leaf) .leaf)) (.x (.y (.z .leaf
      .leaf) (.z .leaf .leaf)) .leaf)) .leaf)) (.y (.y .leaf (.x .leaf .leaf)) (.y (.x (.x (.z
      .leaf .leaf) .leaf) .leaf) .leaf))) .leaf)) .leaf) ?_
  decide +kernel

lemma cellbeyond23 : Band.Clear spanHigh ⟨0,1099511627776⟩ ⟨3624952397824,3985729650688⟩ ⟨12232066859008,15942918602752⟩ := by
  refine Band.checked
    (.x (.y .leaf (.x .leaf (.x .leaf (.z (.y .leaf (.y .leaf (.z .leaf .leaf))) (.y .leaf (.z
      .leaf .leaf)))))) (.x (.y (.z (.y .leaf (.x .leaf .leaf)) (.y .leaf (.x .leaf .leaf))) (.x
      (.x (.z (.y .leaf (.z (.y (.z .leaf .leaf) .leaf) .leaf)) (.y (.z .leaf .leaf) .leaf))
      .leaf) .leaf)) .leaf)) ?_
  decide +kernel

lemma cellbeyond24 : Band.Clear spanHigh ⟨1099511627776,2199023255552⟩ ⟨3264175144960,3985729650688⟩ ⟨8521215115264,15942918602752⟩ := by
  refine Band.checked
    (.y (.x (.y (.x (.z (.y .leaf (.x .leaf .leaf)) (.z (.y .leaf .leaf) .leaf)) .leaf) .leaf)
      .leaf) .leaf) ?_
  decide +kernel

lemma cellbeyond25 : Band.Clear spanHigh ⟨2199023255552,4398046511104⟩ ⟨2542620639232,3985729650688⟩ ⟨1099511627776,15942918602752⟩ := by
  refine Band.checked
    (.y (.z (.x (.y (.z (.y .leaf .leaf) (.y .leaf .leaf)) (.z .leaf .leaf)) (.y (.z .leaf (.y
      .leaf .leaf)) .leaf)) (.y (.x (.z (.x (.y (.z .leaf .leaf) (.z .leaf .leaf)) (.y (.z .leaf
      .leaf) .leaf)) (.x (.y (.z (.y .leaf .leaf) (.y .leaf .leaf)) (.z .leaf (.y .leaf .leaf)))
      (.y (.y (.z .leaf .leaf) .leaf) .leaf))) (.z (.x (.y (.z .leaf .leaf) .leaf) .leaf) .leaf))
      .leaf)) .leaf) ?_
  decide +kernel

lemma cellbeyond26 : Band.Clear spanHigh ⟨0,1099511627776⟩ ⟨2542620639232,3264175144960⟩ ⟨15942918602752,23364622090240⟩ := by
  refine Band.checked
    (.y .leaf (.z .leaf .leaf)) ?_
  decide +kernel

lemma cellbeyond27 : Band.Clear spanHigh ⟨1099511627776,2199023255552⟩ ⟨2542620639232,2903397892096⟩ ⟨15942918602752,19653770346496⟩ := by
  refine Band.checked
    (.x .leaf (.y (.z .leaf (.x .leaf (.y .leaf (.z .leaf .leaf)))) (.z (.x .leaf (.y .leaf
      .leaf)) (.x (.y .leaf (.z .leaf .leaf)) (.y (.z .leaf .leaf) .leaf))))) ?_
  decide +kernel

lemma cellbeyond28 : Band.Clear spanHigh ⟨1099511627776,2199023255552⟩ ⟨2542620639232,2903397892096⟩ ⟨19653770346496,23364622090240⟩ := by
  refine Band.checked
    (.x (.z .leaf .leaf) (.y (.z (.x .leaf (.y (.z .leaf .leaf) (.x .leaf (.z (.y .leaf .leaf) (.y
      .leaf .leaf))))) (.x .leaf (.y (.x .leaf (.y .leaf (.y .leaf (.z .leaf .leaf)))) (.z (.x (.y
      .leaf .leaf) (.y .leaf .leaf)) (.x (.y (.y .leaf .leaf) (.y .leaf .leaf)) (.y (.y .leaf
      .leaf) .leaf)))))) (.z (.x (.y .leaf (.x .leaf .leaf)) (.y (.x (.y (.z .leaf .leaf) .leaf)
      .leaf) .leaf)) (.x (.y (.x .leaf (.y (.z .leaf (.z .leaf .leaf)) .leaf)) .leaf) .leaf)))) ?_
  decide +kernel

lemma cellbeyond29 : Band.Clear spanHigh ⟨1099511627776,2199023255552⟩ ⟨2903397892096,3264175144960⟩ ⟨15942918602752,23364622090240⟩ := by
  refine Band.checked
    (.z (.x (.y (.z .leaf (.x .leaf (.z .leaf .leaf))) (.x (.z .leaf (.y .leaf .leaf)) .leaf)) (.y
      (.z (.x (.y (.z .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) (.x (.y (.x .leaf (.y (.z .leaf
      (.x .leaf .leaf)) .leaf)) (.x (.y (.x .leaf .leaf) .leaf) .leaf)) .leaf)) ?_
  decide +kernel

lemma cellbeyond30 : Band.Clear spanHigh ⟨0,1099511627776⟩ ⟨2542620639232,3264175144960⟩ ⟨23364622090240,30786325577728⟩ := by
  refine Band.checked
    (.y .leaf (.x .leaf (.z (.y .leaf (.z .leaf (.x .leaf (.y .leaf (.x .leaf .leaf))))) (.x .leaf
      (.y (.z .leaf (.z .leaf .leaf)) (.z (.x .leaf (.y (.z .leaf .leaf) .leaf)) (.y (.z .leaf
      .leaf) .leaf))))))) ?_
  decide +kernel

lemma cellbeyond31 : Band.Clear spanHigh ⟨1099511627776,1649267441664⟩ ⟨2542620639232,2903397892096⟩ ⟨23364622090240,27075473833984⟩ := by
  refine Band.checked
    (.x .leaf (.y .leaf (.z (.y .leaf (.z .leaf (.x .leaf (.y .leaf .leaf)))) (.y (.z .leaf (.x
      .leaf (.y .leaf (.x .leaf .leaf)))) (.x (.z .leaf (.y .leaf .leaf)) .leaf))))) ?_
  decide +kernel

lemma cellbeyond32 : Band.Clear spanHigh ⟨1649267441664,1924145348608⟩ ⟨2542620639232,2723009265664⟩ ⟨23364622090240,25220047962112⟩ := by
  refine Band.checked
    (.y .leaf (.x .leaf (.z (.y .leaf (.z .leaf .leaf)) (.y (.z .leaf .leaf) (.x .leaf (.z (.y
      .leaf .leaf) .leaf)))))) ?_
  decide +kernel

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
