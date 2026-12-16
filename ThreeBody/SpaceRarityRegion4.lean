module

public import ThreeBody.SpaceRarityRegion3

/-! # Sign certificates on the transition diagram (4/15) -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

lemma cellbefore1 : Band.Clear spanLow ⟨0,4398046511104⟩ ⟨1099511627776,1821066133504⟩ ⟨1099511627776,30786325577728⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellbefore2 : Band.Clear spanLow ⟨0,2199023255552⟩ ⟨1821066133504,2542620639232⟩ ⟨1099511627776,15942918602752⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellbefore3 : Band.Clear spanLow ⟨2199023255552,3298534883328⟩ ⟨1821066133504,2181843386368⟩ ⟨1099511627776,8521215115264⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellbefore4 : Band.Clear spanLow ⟨2199023255552,3298534883328⟩ ⟨2181843386368,2542620639232⟩ ⟨1099511627776,4810363371520⟩ := by
  refine Band.checked
    (.x .leaf (.y .leaf (.y .leaf (.x .leaf (.z (.z .leaf (.y .leaf (.z .leaf (.x .leaf (.x (.y
      .leaf (.z .leaf (.y .leaf .leaf))) .leaf))))) (.y .leaf (.z (.x (.z .leaf .leaf) (.z (.x (.y
      .leaf (.y .leaf .leaf)) .leaf) (.x (.y .leaf (.x (.z (.z .leaf .leaf) .leaf) .leaf))
      .leaf))) (.x (.z .leaf .leaf) (.x (.y .leaf (.z (.y .leaf (.x (.z .leaf .leaf) .leaf)) (.y
      .leaf (.x .leaf (.z .leaf .leaf))))) .leaf))))))))) ?_
  decide +kernel

lemma cellbefore5 : Band.Clear spanLow ⟨2199023255552,3298534883328⟩ ⟨2181843386368,2542620639232⟩ ⟨4810363371520,8521215115264⟩ := by
  refine Band.checked
    (.x .leaf (.y (.z .leaf .leaf) (.y .leaf (.z (.x .leaf (.y .leaf (.z (.x (.z .leaf .leaf) (.x
      (.y .leaf (.x (.y .leaf .leaf) .leaf)) .leaf)) (.x (.z .leaf .leaf) (.x (.y .leaf (.z .leaf
      .leaf)) .leaf))))) (.x .leaf (.y .leaf (.z (.x (.z .leaf .leaf) (.x (.y .leaf .leaf) .leaf))
      (.x (.z .leaf .leaf) (.z (.y .leaf .leaf) .leaf))))))))) ?_
  decide +kernel

lemma cellbefore6 : Band.Clear spanLow ⟨3298534883328,4398046511104⟩ ⟨1821066133504,2542620639232⟩ ⟨1099511627776,8521215115264⟩ := by
  refine Band.checked
    (.y .leaf (.x (.x (.z (.y .leaf (.y .leaf (.z .leaf .leaf))) (.y .leaf (.y .leaf .leaf)))
      .leaf) .leaf)) ?_
  decide +kernel

lemma cellbefore7 : Band.Clear spanLow ⟨2199023255552,3298534883328⟩ ⟨1821066133504,2181843386368⟩ ⟨8521215115264,15942918602752⟩ := by
  refine Band.checked
    (.z .leaf (.x .leaf (.y .leaf (.z .leaf (.x .leaf (.y .leaf .leaf)))))) ?_
  decide +kernel

lemma cellbefore8 : Band.Clear spanLow ⟨2199023255552,3298534883328⟩ ⟨2181843386368,2542620639232⟩ ⟨8521215115264,12232066859008⟩ := by
  refine Band.checked
    (.x (.y .leaf .leaf) (.y (.x .leaf (.z (.y .leaf .leaf) (.y .leaf .leaf))) (.y .leaf (.z (.x
      .leaf (.y .leaf (.z (.x (.z .leaf .leaf) (.z .leaf .leaf)) (.x (.z .leaf .leaf) .leaf))))
      (.x .leaf (.y .leaf (.x (.y .leaf (.x (.z .leaf .leaf) .leaf)) .leaf))))))) ?_
  decide +kernel

lemma cellbefore9 : Band.Clear spanLow ⟨2199023255552,3298534883328⟩ ⟨2181843386368,2542620639232⟩ ⟨12232066859008,15942918602752⟩ := by
  refine Band.checked
    (.x (.y .leaf .leaf) (.y (.z (.x .leaf (.y (.z .leaf .leaf) .leaf)) (.x (.y .leaf (.z .leaf
      .leaf)) (.x (.y (.y .leaf .leaf) (.z .leaf .leaf)) .leaf))) (.z (.y .leaf (.x (.z .leaf (.y
      .leaf .leaf)) (.x (.y .leaf (.z (.z .leaf .leaf) .leaf)) .leaf))) (.x (.y .leaf (.x .leaf
      (.y .leaf (.z .leaf .leaf)))) (.y (.x .leaf .leaf) (.z (.x .leaf .leaf) .leaf)))))) ?_
  decide +kernel

lemma cellbefore10 : Band.Clear spanLow ⟨3298534883328,4398046511104⟩ ⟨1821066133504,2542620639232⟩ ⟨8521215115264,15942918602752⟩ := by
  refine Band.checked
    (.y .leaf (.x (.y .leaf (.z .leaf .leaf)) .leaf)) ?_
  decide +kernel

lemma cellbefore11 : Band.Clear spanLow ⟨0,2199023255552⟩ ⟨1821066133504,2542620639232⟩ ⟨15942918602752,30786325577728⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellbefore12 : Band.Clear spanLow ⟨2199023255552,3298534883328⟩ ⟨1821066133504,2181843386368⟩ ⟨15942918602752,23364622090240⟩ := by
  refine Band.checked
    (.y .leaf (.z (.x .leaf (.z (.x .leaf (.y .leaf .leaf)) (.x (.z .leaf .leaf) (.y .leaf
      .leaf)))) (.z (.x .leaf (.x (.y (.z .leaf .leaf) (.z (.x .leaf (.y .leaf (.x .leaf .leaf)))
      (.x .leaf (.y .leaf (.z (.x .leaf .leaf) .leaf))))) .leaf)) .leaf))) ?_
  decide +kernel

lemma cellbefore13 : Band.Clear spanLow ⟨2199023255552,2748779069440⟩ ⟨2181843386368,2542620639232⟩ ⟨15942918602752,19653770346496⟩ := by
  refine Band.checked
    (.y .leaf .leaf) ?_
  decide +kernel

lemma cellbefore14 : Band.Clear spanLow ⟨2748779069440,3298534883328⟩ ⟨2181843386368,2362232012800⟩ ⟨15942918602752,19653770346496⟩ := by
  refine Band.checked
    (.z (.x (.y (.z .leaf (.y .leaf .leaf)) (.x .leaf (.y (.z .leaf .leaf) .leaf))) (.x (.y (.y
      .leaf .leaf) (.x (.y (.z .leaf .leaf) .leaf) .leaf)) .leaf)) (.x (.y (.z (.x .leaf (.y .leaf
      (.z .leaf .leaf))) (.x .leaf (.y (.x .leaf (.y .leaf (.z .leaf .leaf))) (.z (.y .leaf .leaf)
      (.y .leaf .leaf))))) (.z (.x .leaf (.y .leaf .leaf)) (.x .leaf (.y (.y .leaf .leaf) (.z
      .leaf .leaf))))) (.x (.y (.z .leaf .leaf) (.y .leaf (.z .leaf .leaf))) .leaf))) ?_
  decide +kernel

lemma cellbefore15 : Band.Clear spanLow ⟨2748779069440,3298534883328⟩ ⟨2362232012800,2542620639232⟩ ⟨15942918602752,19653770346496⟩ := by
  refine Band.checked
    (.z (.x (.y (.y .leaf .leaf) (.x .leaf (.x .leaf .leaf))) (.y (.y .leaf .leaf) .leaf)) (.x (.y
      (.x .leaf (.z (.y .leaf .leaf) (.y .leaf .leaf))) (.x .leaf .leaf)) .leaf)) ?_
  decide +kernel

lemma cellbefore16 : Band.Clear spanLow ⟨2199023255552,2748779069440⟩ ⟨2181843386368,2542620639232⟩ ⟨19653770346496,23364622090240⟩ := by
  refine Band.checked
    (.y .leaf .leaf) ?_
  decide +kernel

lemma cellbefore17 : Band.Clear spanLow ⟨2748779069440,3023656976384⟩ ⟨2181843386368,2272037699584⟩ ⟨19653770346496,20581483282432⟩ := by
  refine Band.checked
    (.x (.y .leaf .leaf) (.y (.z (.x (.z .leaf .leaf) (.y .leaf .leaf)) (.x (.y .leaf (.x .leaf
      (.z (.y .leaf .leaf) (.y .leaf .leaf)))) (.y .leaf .leaf))) (.z (.x (.y (.z .leaf .leaf)
      .leaf) (.x (.y (.z .leaf .leaf) .leaf) .leaf)) (.x (.y (.z .leaf (.y .leaf .leaf)) (.y .leaf
      .leaf)) (.y (.z .leaf .leaf) .leaf))))) ?_
  decide +kernel

lemma cellbefore18 : Band.Clear spanLow ⟨2748779069440,2886218022912⟩ ⟨2181843386368,2272037699584⟩ ⟨20581483282432,21509196218368⟩ := by
  refine Band.checked
    (.y (.y .leaf .leaf) .leaf) ?_
  decide +kernel

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
