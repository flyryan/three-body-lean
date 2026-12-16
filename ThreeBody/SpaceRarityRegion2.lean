module

public import ThreeBody.SpaceRarityRegion1

/-! # Sign certificates on the transition diagram (2/15) -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

lemma cellends1 : Band.Clear wall ⟨0,4398046511104⟩ ⟨1099511627776,2542620639232⟩ ⟨1099511627776,30786325577728⟩ := by
  refine Band.checked
    (.z (.y (.x .leaf (.x .leaf (.y (.y .leaf .leaf) .leaf))) .leaf) (.x (.y .leaf (.z .leaf (.z
      .leaf .leaf))) (.y (.z (.y .leaf .leaf) .leaf) (.z .leaf (.z .leaf .leaf))))) ?_
  decide +kernel

lemma cellends2 : Band.Clear wall ⟨0,4398046511104⟩ ⟨2542620639232,3264175144960⟩ ⟨1099511627776,15942918602752⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellends3 : Band.Clear wall ⟨0,4398046511104⟩ ⟨3264175144960,3624952397824⟩ ⟨1099511627776,15942918602752⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellends4 : Band.Clear wall ⟨0,2199023255552⟩ ⟨3624952397824,3805341024256⟩ ⟨1099511627776,15942918602752⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellends5 : Band.Clear wall ⟨0,1099511627776⟩ ⟨3805341024256,3895535337472⟩ ⟨1099511627776,8521215115264⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellends6 : Band.Clear wall ⟨0,1099511627776⟩ ⟨3895535337472,3985729650688⟩ ⟨1099511627776,4810363371520⟩ := by
  refine Band.checked
    (.z .leaf (.z .leaf (.x (.x .leaf (.y .leaf (.x .leaf (.y .leaf (.z .leaf .leaf))))) (.x (.x
      (.y .leaf (.y .leaf .leaf)) .leaf) .leaf)))) ?_
  decide +kernel

lemma cellends7 : Band.Clear wall ⟨0,1099511627776⟩ ⟨3895535337472,3985729650688⟩ ⟨4810363371520,8521215115264⟩ := by
  refine Band.checked
    (.x (.x .leaf (.y .leaf (.z (.y .leaf (.x .leaf (.z (.z .leaf .leaf) (.z .leaf .leaf)))) (.x
      .leaf (.y .leaf (.z .leaf .leaf)))))) (.y .leaf (.x (.z (.x (.y .leaf (.x (.z (.y .leaf
      .leaf) (.y .leaf (.x (.z .leaf .leaf) .leaf))) .leaf)) .leaf) (.y .leaf (.z (.x (.y .leaf
      (.z (.x .leaf .leaf) (.x .leaf (.x .leaf .leaf)))) .leaf) (.x (.y .leaf (.z (.x .leaf (.x
      .leaf .leaf)) (.x .leaf .leaf))) (.y .leaf .leaf))))) .leaf))) ?_
  decide +kernel

lemma cellends8 : Band.Clear wall ⟨1099511627776,2199023255552⟩ ⟨3805341024256,3985729650688⟩ ⟨1099511627776,8521215115264⟩ := by
  refine Band.checked
    (.z .leaf .leaf) ?_
  decide +kernel

lemma cellends9 : Band.Clear wall ⟨0,1099511627776⟩ ⟨3805341024256,3895535337472⟩ ⟨8521215115264,15942918602752⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellends10 : Band.Clear wall ⟨0,1099511627776⟩ ⟨3895535337472,3985729650688⟩ ⟨8521215115264,12232066859008⟩ := by
  refine Band.checked
    (.x (.x .leaf (.y .leaf (.z (.z (.z .leaf .leaf) .leaf) (.z .leaf .leaf)))) (.y .leaf (.z (.x
      (.y .leaf (.z (.x (.y .leaf (.x (.z .leaf .leaf) .leaf)) (.x (.z (.x .leaf .leaf) .leaf)
      .leaf)) (.x (.y .leaf (.x .leaf .leaf)) (.x .leaf .leaf)))) (.y .leaf .leaf)) (.x (.y .leaf
      (.z (.x (.x .leaf (.z (.z .leaf .leaf) .leaf)) .leaf) (.x (.z .leaf .leaf) .leaf))) (.x (.z
      (.x .leaf .leaf) .leaf) .leaf))))) ?_
  decide +kernel

lemma cellends11 : Band.Clear wall ⟨0,1099511627776⟩ ⟨3895535337472,3985729650688⟩ ⟨12232066859008,15942918602752⟩ := by
  refine Band.checked
    (.x (.x .leaf (.x .leaf (.y .leaf (.z (.z .leaf .leaf) .leaf)))) (.y .leaf (.z (.x (.y .leaf
      (.z (.x (.z .leaf .leaf) .leaf) (.x .leaf .leaf))) (.x .leaf .leaf)) (.x (.y .leaf (.z (.x
      .leaf .leaf) (.x .leaf .leaf))) .leaf)))) ?_
  decide +kernel

lemma cellends12 : Band.Clear wall ⟨1099511627776,2199023255552⟩ ⟨3805341024256,3985729650688⟩ ⟨8521215115264,15942918602752⟩ := by
  refine Band.checked
    (.x (.x (.y .leaf (.z .leaf (.x (.z .leaf .leaf) .leaf))) .leaf) .leaf) ?_
  decide +kernel

lemma cellends13 : Band.Clear wall ⟨2199023255552,4398046511104⟩ ⟨3624952397824,3985729650688⟩ ⟨1099511627776,15942918602752⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellends14 : Band.Clear wall ⟨0,2199023255552⟩ ⟨2542620639232,3264175144960⟩ ⟨15942918602752,30786325577728⟩ := by
  refine Band.checked
    (.z .leaf (.z .leaf (.z .leaf (.y .leaf (.x (.x .leaf (.x .leaf (.z .leaf (.y .leaf (.y .leaf
      .leaf))))) (.x (.z .leaf (.y .leaf (.x (.x (.y .leaf .leaf) .leaf) .leaf))) .leaf)))))) ?_
  decide +kernel

lemma cellends15 : Band.Clear wall ⟨0,2199023255552⟩ ⟨3264175144960,3985729650688⟩ ⟨15942918602752,23364622090240⟩ := by
  refine Band.checked
    (.y .leaf (.y .leaf (.x (.y .leaf (.z (.x (.z (.z .leaf .leaf) .leaf) (.y .leaf (.x (.z (.y
      .leaf (.x (.z .leaf .leaf) .leaf)) (.y .leaf (.z .leaf .leaf))) .leaf))) (.x (.z .leaf
      .leaf) (.x (.y .leaf (.z (.z .leaf .leaf) (.z .leaf .leaf))) .leaf)))) (.y .leaf (.x (.z (.x
      .leaf .leaf) .leaf) .leaf))))) ?_
  decide +kernel

lemma cellends16 : Band.Clear wall ⟨0,2199023255552⟩ ⟨3264175144960,3985729650688⟩ ⟨23364622090240,30786325577728⟩ := by
  refine Band.checked
    (.x (.y (.z .leaf (.z .leaf (.x .leaf (.z .leaf (.z .leaf (.y (.y .leaf .leaf) (.y .leaf
      .leaf))))))) (.z (.y .leaf (.y .leaf (.x (.z .leaf .leaf) (.x (.z (.z .leaf .leaf) .leaf)
      .leaf)))) (.x (.x .leaf (.y (.z .leaf .leaf) (.z .leaf .leaf))) (.y (.z .leaf (.x (.y .leaf
      .leaf) .leaf)) (.x (.z (.y .leaf .leaf) (.y .leaf .leaf)) .leaf))))) (.x (.y (.z .leaf (.y
      (.z .leaf (.z .leaf .leaf)) .leaf)) (.z .leaf .leaf)) .leaf)) ?_
  decide +kernel

lemma cellends17 : Band.Clear wall ⟨2199023255552,4398046511104⟩ ⟨2542620639232,3985729650688⟩ ⟨15942918602752,30786325577728⟩ := by
  refine Band.checked
    (.y (.z .leaf (.z .leaf (.x .leaf .leaf))) (.x (.z (.y .leaf .leaf) (.y .leaf (.x .leaf
      .leaf))) .leaf)) ?_
  decide +kernel

lemma cellends18 : Band.Clear wall ⟨4398046511104,8796093022208⟩ ⟨1099511627776,3985729650688⟩ ⟨1099511627776,30786325577728⟩ := by
  refine Band.checked
    (.y (.x (.z (.y (.y (.y (.z (.x (.x .leaf (.y .leaf .leaf)) (.z .leaf .leaf)) (.x (.y .leaf
      .leaf) .leaf)) .leaf) .leaf) .leaf) (.y (.z (.y .leaf .leaf) .leaf) (.z .leaf (.z .leaf
      .leaf)))) .leaf) .leaf) ?_
  decide +kernel

theorem cert_ends : Band.Clear wall broad middle bearing := by
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  exact cellends1
  refine Band.joinZ ?_ ?_
  refine Band.joinY ?_ ?_
  exact cellends2
  refine Band.joinY ?_ ?_
  exact cellends3
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  exact cellends4
  refine Band.joinZ ?_ ?_
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  exact cellends5
  refine Band.joinZ ?_ ?_
  exact cellends6
  exact cellends7
  exact cellends8
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  exact cellends9
  refine Band.joinZ ?_ ?_
  exact cellends10
  exact cellends11
  exact cellends12
  exact cellends13
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  exact cellends14
  refine Band.joinZ ?_ ?_
  exact cellends15
  exact cellends16
  exact cellends17
  exact cellends18

lemma cellgainT1 : Band.Clear ascent ⟨0,8796093022208⟩ ⟨1099511627776,3985729650688⟩ ⟨1099511627776,30786325577728⟩ := by
  refine Band.checked
    (.x (.y (.x (.z (.z .leaf .leaf) (.y .leaf (.x .leaf (.z (.y .leaf .leaf) .leaf)))) .leaf) (.y
      (.y (.z (.x (.x .leaf (.y (.x .leaf .leaf) .leaf)) .leaf) (.x (.z (.x .leaf (.z (.x .leaf
      .leaf) .leaf)) (.x .leaf .leaf)) .leaf)) .leaf) .leaf)) .leaf) ?_
  decide +kernel

theorem cert_gainT : Band.Clear ascent broad middle bearing := by
  exact cellgainT1

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
