module

public import ThreeBody.SpaceRarityUp5

/-! # Positive second derivative at every stationary point (6/7) -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

lemma spring51 : Band.Clear recovers ⟨2199023255552,2748779069440⟩ ⟨2903397892096,3264175144960⟩ ⟨8521215115264,15942918602752⟩ := by
  refine Band.checked
    (.z (.x (.y (.z (.x .leaf .leaf) (.y .leaf .leaf)) (.z (.x (.y .leaf .leaf) (.y .leaf .leaf))
      (.y .leaf (.x .leaf .leaf)))) (.y (.z (.y .leaf (.x .leaf .leaf)) (.x .leaf (.y .leaf
      .leaf))) (.x .leaf .leaf))) (.x (.y (.z (.y .leaf .leaf) (.y .leaf .leaf)) .leaf) (.y .leaf
      (.z (.x (.y .leaf .leaf) .leaf) .leaf)))) ?_
  decide +kernel

lemma spring52 : Band.Clear recovers ⟨2748779069440,3298534883328⟩ ⟨2542620639232,3264175144960⟩ ⟨8521215115264,15942918602752⟩ := by
  refine Band.checked
    (.y (.z (.x (.y (.z (.x .leaf .leaf) (.x .leaf .leaf)) (.z (.y .leaf (.x .leaf .leaf)) (.y
      .leaf (.x .leaf .leaf)))) (.y (.z (.y .leaf .leaf) (.x .leaf .leaf)) (.x (.y (.z .leaf
      .leaf) .leaf) .leaf))) (.x (.y (.z (.x .leaf .leaf) (.x .leaf .leaf)) (.z .leaf .leaf)) (.z
      (.y .leaf (.y .leaf .leaf)) .leaf))) (.x (.y (.z (.z .leaf (.x (.y .leaf .leaf) .leaf)) (.z
      (.x .leaf .leaf) .leaf)) .leaf) .leaf)) ?_
  decide +kernel

lemma spring53 : Band.Clear recovers ⟨2199023255552,3298534883328⟩ ⟨3264175144960,3985729650688⟩ ⟨1099511627776,15942918602752⟩ := by
  refine Band.checked
    (.z .leaf (.x (.y (.z .leaf (.x (.y (.x (.y .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf))
      ?_
  decide +kernel

lemma spring54 : Band.Clear recovers ⟨3298534883328,4398046511104⟩ ⟨2542620639232,3985729650688⟩ ⟨1099511627776,15942918602752⟩ := by
  refine Band.checked
    (.y (.x (.y (.y (.x (.z (.z .leaf (.z .leaf (.x (.y .leaf .leaf) .leaf))) (.z (.x (.y (.z
      .leaf .leaf) .leaf) .leaf) (.x .leaf .leaf))) .leaf) .leaf) .leaf) .leaf) .leaf) ?_
  decide +kernel

lemma spring55 : Band.Clear recovers ⟨2199023255552,3298534883328⟩ ⟨2542620639232,3264175144960⟩ ⟨15942918602752,23364622090240⟩ := by
  refine Band.checked
    (.x (.y (.z (.x (.y (.z (.x .leaf .leaf) (.x .leaf .leaf)) (.z (.x .leaf .leaf) (.x .leaf
      .leaf))) (.y (.z (.x .leaf .leaf) (.x .leaf .leaf)) (.z (.x .leaf .leaf) .leaf))) (.x (.y
      (.z (.x .leaf .leaf) (.x .leaf .leaf)) (.z (.x .leaf .leaf) (.x .leaf .leaf))) (.y (.z (.x
      .leaf .leaf) .leaf) .leaf))) (.z (.x (.y (.z (.y .leaf .leaf) .leaf) .leaf) .leaf) .leaf))
      (.z (.y (.x (.y (.z (.x .leaf .leaf) .leaf) .leaf) .leaf) (.y .leaf (.x .leaf .leaf)))
      .leaf)) ?_
  decide +kernel

lemma spring56 : Band.Clear recovers ⟨2199023255552,3298534883328⟩ ⟨2542620639232,3264175144960⟩ ⟨23364622090240,30786325577728⟩ := by
  refine Band.checked
    (.x (.y (.z (.x (.y (.z (.x .leaf .leaf) (.x .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf)
      ?_
  decide +kernel

lemma spring57 : Band.Clear recovers ⟨2199023255552,3298534883328⟩ ⟨3264175144960,3985729650688⟩ ⟨15942918602752,30786325577728⟩ := by
  refine Band.checked
    (.z (.x (.y (.z (.x (.y .leaf .leaf) .leaf) .leaf) .leaf) .leaf) (.x .leaf (.y .leaf .leaf)))
      ?_
  decide +kernel

lemma spring58 : Band.Clear recovers ⟨3298534883328,4398046511104⟩ ⟨2542620639232,3985729650688⟩ ⟨15942918602752,30786325577728⟩ := by
  refine Band.checked
    (.y (.z (.x (.y (.z (.x .leaf (.y .leaf .leaf)) .leaf) .leaf) .leaf) (.x .leaf (.y .leaf
      .leaf))) .leaf) ?_
  decide +kernel

lemma spring59 : Band.Clear recovers ⟨4398046511104,5497558138880⟩ ⟨1099511627776,1821066133504⟩ ⟨1099511627776,15942918602752⟩ := by
  refine Band.checked
    (.z (.x (.y (.z .leaf (.y .leaf .leaf)) (.z (.y .leaf .leaf) (.y .leaf .leaf))) (.y (.z (.x
      .leaf .leaf) (.y .leaf .leaf)) (.z (.x .leaf .leaf) (.y .leaf .leaf)))) (.x (.y (.z (.y
      .leaf .leaf) (.y .leaf .leaf)) (.z (.y .leaf .leaf) (.x (.y .leaf .leaf) (.y .leaf .leaf))))
      (.y (.z (.y .leaf .leaf) (.y .leaf (.x .leaf .leaf))) (.z (.y .leaf .leaf) (.x (.y .leaf
      .leaf) (.y .leaf .leaf)))))) ?_
  decide +kernel

lemma spring60 : Band.Clear recovers ⟨4398046511104,5497558138880⟩ ⟨1821066133504,2542620639232⟩ ⟨1099511627776,15942918602752⟩ := by
  refine Band.checked
    (.x (.y (.z (.x (.y (.z .leaf .leaf) .leaf) .leaf) (.z (.y .leaf .leaf) (.x (.y .leaf .leaf)
      (.y .leaf .leaf)))) .leaf) .leaf) ?_
  decide +kernel

lemma spring61 : Band.Clear recovers ⟨5497558138880,6597069766656⟩ ⟨1099511627776,2542620639232⟩ ⟨1099511627776,15942918602752⟩ := by
  refine Band.checked
    (.y (.x (.y (.z (.z (.y .leaf .leaf) (.y .leaf .leaf)) (.z (.y .leaf (.x .leaf .leaf)) (.x (.y
      .leaf .leaf) (.y .leaf .leaf)))) .leaf) .leaf) .leaf) ?_
  decide +kernel

lemma spring62 : Band.Clear recovers ⟨4398046511104,5497558138880⟩ ⟨1099511627776,2542620639232⟩ ⟨15942918602752,30786325577728⟩ := by
  refine Band.checked
    (.y (.z (.x (.y (.z (.y .leaf (.x .leaf .leaf)) (.x (.y .leaf .leaf) (.y .leaf (.z .leaf
      .leaf)))) (.z (.x (.y .leaf .leaf) .leaf) .leaf)) (.y (.z (.x (.y .leaf .leaf) (.y .leaf
      .leaf)) (.x (.y .leaf .leaf) .leaf)) .leaf)) (.x (.y (.z (.y (.z .leaf .leaf) .leaf) .leaf)
      .leaf) .leaf)) (.z (.x (.y (.x .leaf .leaf) .leaf) (.y (.z .leaf .leaf) .leaf)) (.y .leaf
      .leaf))) ?_
  decide +kernel

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
