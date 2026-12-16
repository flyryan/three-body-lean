module

public import ThreeBody.SpaceRarityRegion2

/-! # Sign certificates on the transition diagram (3/15) -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

lemma celldecreases1 : Band.Clear fall ⟨0,8796093022208⟩ ⟨1099511627776,1821066133504⟩ ⟨1099511627776,30786325577728⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma celldecreases2 : Band.Clear fall ⟨0,8796093022208⟩ ⟨1821066133504,2542620639232⟩ ⟨1099511627776,15942918602752⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma celldecreases3 : Band.Clear fall ⟨0,2199023255552⟩ ⟨1821066133504,2542620639232⟩ ⟨15942918602752,30786325577728⟩ := by
  refine Band.checked
    (.x .leaf (.z (.y .leaf (.y .leaf .leaf)) (.y .leaf (.z (.x .leaf (.y (.z .leaf .leaf) .leaf))
      .leaf)))) ?_
  decide +kernel

lemma celldecreases4 : Band.Clear fall ⟨2199023255552,3298534883328⟩ ⟨1821066133504,2181843386368⟩ ⟨15942918602752,23364622090240⟩ := by
  refine Band.checked
    (.y .leaf (.z (.x .leaf (.z .leaf (.y (.x .leaf .leaf) .leaf))) (.x (.z .leaf (.x .leaf (.y
      .leaf (.z .leaf .leaf)))) (.z (.x (.y (.z .leaf .leaf) (.z (.x .leaf .leaf) (.x .leaf
      .leaf))) (.y (.z .leaf .leaf) (.z .leaf .leaf))) (.x (.y (.z (.x .leaf .leaf) .leaf) (.z (.y
      .leaf .leaf) (.y .leaf .leaf))) (.y (.z .leaf .leaf) (.y .leaf .leaf))))))) ?_
  decide +kernel

lemma celldecreases5 : Band.Clear fall ⟨2199023255552,3298534883328⟩ ⟨2181843386368,2542620639232⟩ ⟨15942918602752,23364622090240⟩ := by
  refine Band.checked
    (.z .leaf (.y (.y (.x (.x .leaf (.z (.z .leaf .leaf) (.z (.x .leaf (.y .leaf (.z .leaf
      .leaf))) (.x .leaf (.y (.z .leaf .leaf) (.z .leaf .leaf)))))) (.z (.z .leaf (.x (.y .leaf
      (.x .leaf .leaf)) (.x .leaf .leaf))) (.x (.z (.y .leaf (.x .leaf .leaf)) (.x (.y .leaf (.z
      .leaf .leaf)) (.y .leaf .leaf))) .leaf))) .leaf) .leaf)) ?_
  decide +kernel

lemma celldecreases6 : Band.Clear fall ⟨3298534883328,4398046511104⟩ ⟨1821066133504,2542620639232⟩ ⟨15942918602752,23364622090240⟩ := by
  refine Band.checked
    (.y (.y .leaf (.x (.z (.z .leaf (.y .leaf .leaf)) (.x (.z (.y .leaf .leaf) .leaf) .leaf))
      .leaf)) (.z .leaf .leaf)) ?_
  decide +kernel

lemma celldecreases7 : Band.Clear fall ⟨2199023255552,4398046511104⟩ ⟨1821066133504,2542620639232⟩ ⟨23364622090240,30786325577728⟩ := by
  refine Band.checked
    (.y .leaf (.x (.z (.y (.z (.y (.z (.x (.x .leaf (.x (.y .leaf (.x .leaf (.z (.y .leaf .leaf)
      (.y .leaf .leaf)))) (.y (.z .leaf .leaf) (.y .leaf (.z .leaf .leaf))))) (.x (.x (.y .leaf
      (.z .leaf .leaf)) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) ?_
  decide +kernel

lemma celldecreases8 : Band.Clear fall ⟨4398046511104,8796093022208⟩ ⟨1821066133504,2542620639232⟩ ⟨15942918602752,30786325577728⟩ := by
  refine Band.checked
    (.x (.x (.z (.y (.y .leaf (.x .leaf .leaf)) (.x .leaf .leaf)) (.y .leaf .leaf)) .leaf) .leaf)
      ?_
  decide +kernel

lemma celldecreases9 : Band.Clear fall ⟨0,8796093022208⟩ ⟨2542620639232,3985729650688⟩ ⟨1099511627776,30786325577728⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

theorem cert_decreases : Band.Clear fall broad middle bearing := by
  refine Band.joinY ?_ ?_
  refine Band.joinY ?_ ?_
  exact celldecreases1
  refine Band.joinZ ?_ ?_
  exact celldecreases2
  refine Band.joinX ?_ ?_
  refine Band.joinX ?_ ?_
  exact celldecreases3
  refine Band.joinZ ?_ ?_
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  exact celldecreases4
  exact celldecreases5
  exact celldecreases6
  exact celldecreases7
  exact celldecreases8
  exact celldecreases9

lemma cellgainK1 : Band.Clear gain ⟨0,4398046511104⟩ ⟨1099511627776,1821066133504⟩ ⟨1099511627776,30786325577728⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellgainK2 : Band.Clear gain ⟨0,4398046511104⟩ ⟨1821066133504,2542620639232⟩ ⟨1099511627776,15942918602752⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellgainK3 : Band.Clear gain ⟨0,2199023255552⟩ ⟨1821066133504,2542620639232⟩ ⟨15942918602752,30786325577728⟩ := by
  refine Band.checked
    (.x .leaf (.z (.y .leaf (.z .leaf (.x .leaf (.y .leaf (.z .leaf (.x .leaf .leaf)))))) (.y
      .leaf (.z (.x .leaf (.y (.z .leaf .leaf) (.z (.x .leaf .leaf) (.x .leaf .leaf)))) .leaf))))
      ?_
  decide +kernel

lemma cellgainK4 : Band.Clear gain ⟨2199023255552,3298534883328⟩ ⟨1821066133504,2181843386368⟩ ⟨15942918602752,23364622090240⟩ := by
  refine Band.checked
    (.z (.x .leaf (.y (.z .leaf (.z .leaf .leaf)) (.z .leaf (.y (.x .leaf (.z .leaf .leaf))
      .leaf)))) (.x (.y .leaf (.z .leaf (.x .leaf (.y .leaf (.z .leaf .leaf))))) (.y (.z (.x .leaf
      (.y .leaf (.x .leaf (.z .leaf .leaf)))) .leaf) (.z (.x (.y (.z .leaf .leaf) (.z .leaf
      .leaf)) (.y (.z .leaf .leaf) .leaf)) (.x (.y (.z (.x .leaf .leaf) .leaf) (.z .leaf .leaf))
      (.y (.z .leaf .leaf) .leaf)))))) ?_
  decide +kernel

lemma cellgainK5 : Band.Clear gain ⟨2199023255552,3298534883328⟩ ⟨2181843386368,2542620639232⟩ ⟨15942918602752,23364622090240⟩ := by
  refine Band.checked
    (.z .leaf (.x (.y (.z (.x .leaf (.y .leaf .leaf)) (.y (.x .leaf .leaf) .leaf)) (.z .leaf
      .leaf)) (.y (.z (.z .leaf .leaf) (.y .leaf .leaf)) (.z .leaf .leaf)))) ?_
  decide +kernel

lemma cellgainK6 : Band.Clear gain ⟨3298534883328,4398046511104⟩ ⟨1821066133504,2542620639232⟩ ⟨15942918602752,23364622090240⟩ := by
  refine Band.checked
    (.y (.z (.x (.y (.y .leaf (.z .leaf (.x (.z (.x .leaf .leaf) (.x .leaf .leaf)) (.z .leaf
      .leaf)))) (.z .leaf (.x (.z .leaf .leaf) .leaf))) (.y (.x (.y .leaf (.z .leaf .leaf)) .leaf)
      .leaf)) (.x (.y (.z (.y .leaf (.x (.z .leaf .leaf) .leaf)) .leaf) (.x (.z (.y .leaf .leaf)
      .leaf) .leaf)) .leaf)) (.z .leaf .leaf)) ?_
  decide +kernel

lemma cellgainK7 : Band.Clear gain ⟨2199023255552,4398046511104⟩ ⟨1821066133504,2542620639232⟩ ⟨23364622090240,30786325577728⟩ := by
  refine Band.checked
    (.y .leaf (.x (.z (.x (.y (.z (.y (.x .leaf .leaf) .leaf) .leaf) (.z .leaf .leaf)) (.y (.z (.x
      .leaf .leaf) .leaf) .leaf)) .leaf) .leaf)) ?_
  decide +kernel

lemma cellgainK8 : Band.Clear gain ⟨0,4398046511104⟩ ⟨2542620639232,3985729650688⟩ ⟨1099511627776,30786325577728⟩ := by
  refine Band.checked
    (.z .leaf (.y (.z .leaf (.y (.x (.x .leaf (.z (.y (.z .leaf (.x .leaf .leaf)) .leaf) (.x (.y
      (.z .leaf .leaf) .leaf) (.y (.z .leaf .leaf) .leaf)))) (.x (.z (.x (.z .leaf .leaf) .leaf)
      .leaf) .leaf)) .leaf)) .leaf)) ?_
  decide +kernel

lemma cellgainK9 : Band.Clear gain ⟨4398046511104,8796093022208⟩ ⟨1099511627776,3985729650688⟩ ⟨1099511627776,30786325577728⟩ := by
  refine Band.checked
    (.y (.x (.y .leaf (.z .leaf (.x (.z (.y (.z (.x (.y .leaf .leaf) .leaf) (.x .leaf .leaf)) (.x
      .leaf .leaf)) (.y .leaf .leaf)) .leaf))) .leaf) .leaf) ?_
  decide +kernel

theorem cert_gainK : Band.Clear gain broad middle bearing := by
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  refine Band.joinY ?_ ?_
  exact cellgainK1
  refine Band.joinZ ?_ ?_
  exact cellgainK2
  refine Band.joinX ?_ ?_
  exact cellgainK3
  refine Band.joinZ ?_ ?_
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  exact cellgainK4
  exact cellgainK5
  exact cellgainK6
  exact cellgainK7
  exact cellgainK8
  exact cellgainK9

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
