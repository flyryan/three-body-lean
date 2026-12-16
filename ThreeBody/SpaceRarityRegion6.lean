module

public import ThreeBody.SpaceRarityRegion5

/-! # Sign certificates on the transition diagram (6/15) -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

lemma cellbeyond1 : Band.Clear spanHigh ⟨0,8796093022208⟩ ⟨1099511627776,2542620639232⟩ ⟨1099511627776,30786325577728⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellbeyond2 : Band.Clear spanHigh ⟨0,2199023255552⟩ ⟨2542620639232,3264175144960⟩ ⟨1099511627776,15942918602752⟩ := by
  refine Band.checked
    (.z (.x .leaf (.y (.z .leaf (.x .leaf .leaf)) (.z (.x (.y .leaf (.z .leaf (.x .leaf .leaf)))
      (.y .leaf .leaf)) (.x (.y .leaf (.z .leaf (.x .leaf .leaf))) (.y (.z .leaf .leaf) .leaf)))))
      (.x .leaf (.y (.x .leaf (.z (.y .leaf (.z .leaf .leaf)) (.y .leaf (.x .leaf (.z (.y .leaf
      .leaf) (.y .leaf .leaf)))))) (.z (.x (.y .leaf (.x .leaf (.y .leaf (.z .leaf .leaf)))) (.y
      (.y .leaf .leaf) .leaf)) (.x (.y .leaf (.x .leaf (.z (.y .leaf .leaf) .leaf))) (.y (.x (.y
      (.z .leaf .leaf) .leaf) .leaf) .leaf)))))) ?_
  decide +kernel

lemma cellbeyond3 : Band.Clear spanHigh ⟨0,1099511627776⟩ ⟨3264175144960,3624952397824⟩ ⟨1099511627776,8521215115264⟩ := by
  refine Band.checked
    (.x .leaf (.z (.y .leaf (.z .leaf (.x .leaf (.y .leaf (.x .leaf .leaf))))) (.y .leaf (.x .leaf
      (.y .leaf (.x .leaf .leaf)))))) ?_
  decide +kernel

lemma cellbeyond4 : Band.Clear spanHigh ⟨0,1099511627776⟩ ⟨3624952397824,3985729650688⟩ ⟨1099511627776,2954937499648⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellbeyond5 : Band.Clear spanHigh ⟨0,549755813888⟩ ⟨3624952397824,3985729650688⟩ ⟨2954937499648,4810363371520⟩ := by
  refine Band.checked
    (.y .leaf (.x .leaf (.y (.x .leaf (.y .leaf (.x .leaf (.z (.z .leaf (.z .leaf .leaf))
      .leaf)))) (.z .leaf (.x (.y .leaf .leaf) (.y (.z (.x .leaf (.y (.z .leaf .leaf) (.z .leaf
      .leaf))) (.x .leaf (.y (.z .leaf .leaf) (.z .leaf .leaf)))) (.z (.x .leaf (.y (.z .leaf
      .leaf) .leaf)) (.y .leaf .leaf)))))))) ?_
  decide +kernel

lemma cellbeyond6 : Band.Clear spanHigh ⟨549755813888,824633720832⟩ ⟨3624952397824,3805341024256⟩ ⟨2954937499648,4810363371520⟩ := by
  refine Band.checked
    (.y (.z .leaf .leaf) (.z (.z .leaf (.x .leaf (.y (.x .leaf .leaf) .leaf))) (.x .leaf (.y (.x
      .leaf .leaf) .leaf)))) ?_
  decide +kernel

lemma cellbeyond7 : Band.Clear spanHigh ⟨549755813888,687194767360⟩ ⟨3805341024256,3895535337472⟩ ⟨2954937499648,3882650435584⟩ := by
  refine Band.checked
    (.z .leaf (.z .leaf (.z .leaf (.y (.x .leaf (.y .leaf .leaf)) (.x (.z .leaf (.y (.x .leaf (.x
      .leaf .leaf)) (.y (.x .leaf (.x (.y .leaf .leaf) .leaf)) .leaf))) .leaf))))) ?_
  decide +kernel

lemma cellbeyond8 : Band.Clear spanHigh ⟨549755813888,687194767360⟩ ⟨3805341024256,3895535337472⟩ ⟨3882650435584,4810363371520⟩ := by
  refine Band.checked
    (.y (.x .leaf (.x (.z (.y .leaf (.z .leaf .leaf)) .leaf) .leaf)) (.x (.z (.y (.x .leaf (.z (.y
      .leaf (.x .leaf .leaf)) .leaf)) (.z (.x (.y .leaf (.z .leaf .leaf)) (.y (.x (.x .leaf .leaf)
      .leaf) .leaf)) (.x (.y .leaf (.z .leaf .leaf)) (.y (.x (.z .leaf .leaf) .leaf) .leaf)))) (.y
      .leaf (.z (.x .leaf (.y (.x .leaf .leaf) .leaf)) (.x .leaf (.y (.x .leaf .leaf) .leaf)))))
      .leaf)) ?_
  decide +kernel

lemma cellbeyond9 : Band.Clear spanHigh ⟨549755813888,687194767360⟩ ⟨3895535337472,3985729650688⟩ ⟨2954937499648,4810363371520⟩ := by
  refine Band.checked
    (.z .leaf (.x (.y (.z (.x (.y (.z (.y (.z .leaf .leaf) (.z .leaf .leaf)) (.y (.z .leaf .leaf)
      .leaf)) (.y (.z .leaf .leaf) .leaf)) .leaf) (.x (.y (.z (.y .leaf .leaf) (.y .leaf .leaf))
      (.x (.z .leaf .leaf) .leaf)) .leaf)) (.z .leaf (.z .leaf .leaf))) .leaf)) ?_
  decide +kernel

lemma cellbeyond10 : Band.Clear spanHigh ⟨687194767360,824633720832⟩ ⟨3805341024256,3985729650688⟩ ⟨2954937499648,4810363371520⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellbeyond11 : Band.Clear spanHigh ⟨824633720832,1099511627776⟩ ⟨3624952397824,3985729650688⟩ ⟨2954937499648,4810363371520⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellbeyond12 : Band.Clear spanHigh ⟨0,549755813888⟩ ⟨3624952397824,3985729650688⟩ ⟨4810363371520,8521215115264⟩ := by
  refine Band.checked
    (.y .leaf (.x .leaf (.z (.y (.z .leaf .leaf) (.z (.x (.y .leaf .leaf) (.y (.x .leaf (.z (.y
      .leaf .leaf) (.y .leaf .leaf))) (.z (.y .leaf .leaf) (.y .leaf .leaf)))) (.x .leaf (.y (.x
      .leaf (.y .leaf (.z .leaf .leaf))) (.x .leaf (.z (.y .leaf .leaf) (.y .leaf .leaf))))))) (.y
      .leaf (.x .leaf (.z (.y (.z (.x .leaf .leaf) .leaf) (.z .leaf .leaf)) (.y .leaf (.z .leaf
      .leaf)))))))) ?_
  decide +kernel

lemma cellbeyond13 : Band.Clear spanHigh ⟨549755813888,1099511627776⟩ ⟨3624952397824,3805341024256⟩ ⟨4810363371520,8521215115264⟩ := by
  refine Band.checked
    (.z (.x (.y .leaf (.x .leaf (.x (.z (.y .leaf .leaf) .leaf) .leaf))) .leaf) (.x (.y .leaf (.x
      .leaf (.x (.z .leaf .leaf) .leaf))) .leaf)) ?_
  decide +kernel

lemma cellbeyond14 : Band.Clear spanHigh ⟨549755813888,687194767360⟩ ⟨3805341024256,3895535337472⟩ ⟨4810363371520,6665789243392⟩ := by
  refine Band.checked
    (.z (.y (.x .leaf (.x .leaf .leaf)) (.x (.y .leaf (.z (.x .leaf (.x (.z (.y .leaf .leaf)
      .leaf) .leaf)) (.x .leaf (.x .leaf .leaf)))) .leaf)) (.y (.z .leaf .leaf) (.x (.z (.y .leaf
      (.z .leaf .leaf)) .leaf) .leaf))) ?_
  decide +kernel

lemma cellbeyond15 : Band.Clear spanHigh ⟨549755813888,687194767360⟩ ⟨3895535337472,3985729650688⟩ ⟨4810363371520,6665789243392⟩ := by
  refine Band.checked
    (.x (.z (.y (.z (.x (.y (.z (.y .leaf .leaf) (.y .leaf .leaf)) (.z (.y .leaf .leaf) .leaf))
      .leaf) (.x (.y (.z (.y .leaf .leaf) .leaf) (.z .leaf .leaf)) .leaf)) (.y (.x (.x (.z (.z
      .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) (.y (.z (.x (.y (.z .leaf .leaf) (.z .leaf .leaf))
      .leaf) (.x (.y .leaf (.z .leaf .leaf)) .leaf)) (.y (.x (.z (.z .leaf .leaf) .leaf) .leaf)
      .leaf))) .leaf) ?_
  decide +kernel

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
