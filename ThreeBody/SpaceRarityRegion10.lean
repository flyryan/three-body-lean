module

public import ThreeBody.SpaceRarityRegion9

/-! # Sign certificates on the transition diagram (10/15) -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

lemma cellexcluded20 : Band.Clear exterior ⟨1649267441664,2199023255552⟩ ⟨2362232012800,2542620639232⟩ ⟨28930899705856,30786325577728⟩ := by
  refine Band.checked
    (.x (.y (.x .leaf (.z (.y .leaf .leaf) (.y .leaf .leaf))) (.z (.x (.y .leaf (.z .leaf .leaf))
      (.y .leaf (.z .leaf .leaf))) (.y .leaf .leaf))) (.y (.z (.y .leaf .leaf) (.y .leaf .leaf))
      (.x (.z (.y .leaf .leaf) (.y .leaf .leaf)) .leaf))) ?_
  decide +kernel

lemma cellexcluded21 : Band.Clear exterior ⟨2199023255552,3298534883328⟩ ⟨1099511627776,1821066133504⟩ ⟨15942918602752,23364622090240⟩ := by
  refine Band.checked
    (.y .leaf (.z .leaf (.x .leaf (.y .leaf (.z .leaf (.x .leaf .leaf)))))) ?_
  decide +kernel

lemma cellexcluded22 : Band.Clear exterior ⟨3298534883328,4398046511104⟩ ⟨1099511627776,1821066133504⟩ ⟨15942918602752,23364622090240⟩ := by
  refine Band.checked
    (.y (.z (.x .leaf (.y .leaf (.z .leaf .leaf))) (.x .leaf (.y .leaf .leaf))) (.z (.x (.y .leaf
      (.z (.x .leaf (.y .leaf (.x .leaf (.z (.y .leaf .leaf) (.y .leaf .leaf))))) (.x .leaf (.y
      (.z .leaf .leaf) (.y .leaf .leaf))))) (.y (.y .leaf (.z .leaf .leaf)) (.z (.x (.y (.z .leaf
      .leaf) (.y .leaf .leaf)) (.y .leaf (.z .leaf .leaf))) (.y .leaf (.x .leaf .leaf))))) (.x (.y
      (.x .leaf (.y .leaf .leaf)) (.z (.x (.y .leaf (.y .leaf .leaf)) (.y .leaf .leaf)) (.y .leaf
      .leaf))) (.y (.z .leaf .leaf) (.z (.y .leaf .leaf) .leaf))))) ?_
  decide +kernel

lemma cellexcluded23 : Band.Clear exterior ⟨2199023255552,4398046511104⟩ ⟨1099511627776,1821066133504⟩ ⟨23364622090240,30786325577728⟩ := by
  refine Band.checked
    (.x (.y (.z .leaf (.x .leaf (.y .leaf (.z .leaf .leaf)))) (.z (.x .leaf (.y (.z .leaf (.y
      .leaf .leaf)) (.z (.x .leaf (.y .leaf .leaf)) (.y .leaf .leaf)))) (.x (.y .leaf (.z .leaf
      (.x .leaf (.y .leaf .leaf)))) (.y (.y .leaf .leaf) (.y .leaf .leaf))))) (.y (.z (.y .leaf
      .leaf) (.y .leaf .leaf)) (.z (.x (.y (.z .leaf .leaf) (.y .leaf .leaf)) (.y .leaf .leaf))
      (.y .leaf .leaf)))) ?_
  decide +kernel

lemma cellexcluded24 : Band.Clear exterior ⟨2199023255552,3298534883328⟩ ⟨1821066133504,2181843386368⟩ ⟨15942918602752,19653770346496⟩ := by
  refine Band.checked
    (.x .leaf (.y (.z .leaf (.z .leaf .leaf)) .leaf)) ?_
  decide +kernel

lemma cellexcluded25 : Band.Clear exterior ⟨2199023255552,2748779069440⟩ ⟨1821066133504,2181843386368⟩ ⟨19653770346496,23364622090240⟩ := by
  refine Band.checked
    (.y .leaf (.z .leaf (.x .leaf (.y .leaf (.z .leaf .leaf))))) ?_
  decide +kernel

lemma cellexcluded26 : Band.Clear exterior ⟨2748779069440,3298534883328⟩ ⟨1821066133504,2001454759936⟩ ⟨19653770346496,23364622090240⟩ := by
  refine Band.checked
    (.z (.x .leaf (.y .leaf (.x .leaf (.z (.y .leaf (.y .leaf .leaf)) (.y (.z .leaf .leaf) (.y
      .leaf .leaf)))))) (.x (.z .leaf .leaf) (.y (.x .leaf (.y .leaf .leaf)) (.z (.x (.y .leaf (.z
      .leaf .leaf)) (.y .leaf .leaf)) (.y .leaf .leaf))))) ?_
  decide +kernel

lemma cellexcluded27 : Band.Clear exterior ⟨2748779069440,3298534883328⟩ ⟨2001454759936,2181843386368⟩ ⟨19653770346496,21509196218368⟩ := by
  refine Band.checked
    (.y (.z .leaf (.x .leaf (.x (.y (.z .leaf (.y .leaf .leaf)) (.z .leaf (.y (.x .leaf .leaf)
      .leaf))) (.y (.z (.y .leaf .leaf) (.y .leaf .leaf)) (.z .leaf (.y .leaf .leaf)))))) .leaf)
      ?_
  decide +kernel

lemma cellexcluded28 : Band.Clear exterior ⟨2748779069440,3023656976384⟩ ⟨2001454759936,2091649073152⟩ ⟨21509196218368,23364622090240⟩ := by
  refine Band.checked
    (.z (.x .leaf (.y .leaf (.z .leaf (.x .leaf (.y .leaf .leaf))))) (.x .leaf (.y (.y .leaf
      .leaf) (.y .leaf (.z .leaf .leaf))))) ?_
  decide +kernel

lemma cellexcluded29 : Band.Clear exterior ⟨2748779069440,3023656976384⟩ ⟨2091649073152,2181843386368⟩ ⟨21509196218368,22436909154304⟩ := by
  refine Band.checked
    (.x (.y .leaf (.z .leaf (.x .leaf (.y .leaf .leaf)))) (.y (.z (.x .leaf (.y (.z .leaf .leaf)
      .leaf)) (.x (.y .leaf (.x .leaf (.y .leaf .leaf))) (.y .leaf (.z .leaf .leaf)))) (.z .leaf
      (.y (.z .leaf (.y .leaf .leaf)) .leaf)))) ?_
  decide +kernel

lemma cellexcluded30 : Band.Clear exterior ⟨2748779069440,3023656976384⟩ ⟨2091649073152,2181843386368⟩ ⟨22436909154304,23364622090240⟩ := by
  refine Band.checked
    (.x (.y (.x .leaf (.z (.y .leaf .leaf) (.y .leaf .leaf))) (.z (.x (.z .leaf .leaf) (.y (.x
      .leaf (.y .leaf .leaf)) (.z .leaf (.y .leaf .leaf)))) (.x (.y (.z .leaf .leaf) (.y .leaf (.z
      .leaf .leaf))) (.y (.z .leaf .leaf) (.z .leaf .leaf))))) (.y (.z (.y .leaf (.z .leaf .leaf))
      (.y .leaf .leaf)) (.z (.x (.y (.z .leaf .leaf) (.z .leaf .leaf)) .leaf) (.y .leaf .leaf))))
      ?_
  decide +kernel

lemma cellexcluded31 : Band.Clear exterior ⟨3023656976384,3298534883328⟩ ⟨2001454759936,2181843386368⟩ ⟨21509196218368,23364622090240⟩ := by
  refine Band.checked
    (.y (.z (.x (.y (.z (.y .leaf .leaf) .leaf) (.z (.y .leaf .leaf) (.y .leaf .leaf))) (.y (.z
      .leaf .leaf) (.y .leaf .leaf))) (.x (.y (.z .leaf .leaf) (.z .leaf .leaf)) (.y .leaf
      .leaf))) (.x (.z (.y (.z (.y (.z .leaf .leaf) .leaf) (.y .leaf .leaf)) (.z .leaf .leaf)) (.y
      (.y .leaf .leaf) .leaf)) .leaf)) ?_
  decide +kernel

lemma cellexcluded32 : Band.Clear exterior ⟨2199023255552,3298534883328⟩ ⟨2181843386368,2542620639232⟩ ⟨15942918602752,23364622090240⟩ := by
  refine Band.checked
    (.z .leaf (.y (.z .leaf (.y (.z .leaf (.x (.x .leaf (.x .leaf (.y (.z .leaf (.x .leaf (.y (.z
      .leaf .leaf) (.z .leaf (.x .leaf (.y .leaf (.z .leaf .leaf))))))) .leaf))) (.x (.y (.z .leaf
      (.x (.x (.y (.z (.y .leaf .leaf) (.y .leaf .leaf)) (.z .leaf (.y .leaf .leaf))) (.y (.y
      .leaf .leaf) .leaf)) .leaf)) .leaf) .leaf))) .leaf)) .leaf)) ?_
  decide +kernel

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
