module

public import ThreeBody.SpaceRarityUp3

/-! # Positive second derivative at every stationary point (4/7) -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

lemma spring33 : Band.Clear recovers ⟨2199023255552,3298534883328⟩ ⟨1099511627776,1821066133504⟩ ⟨23364622090240,30786325577728⟩ := by
  refine Band.checked
    (.x (.y .leaf (.z .leaf (.x .leaf (.y .leaf (.z .leaf (.x .leaf (.y .leaf .leaf))))))) (.y (.z
      .leaf (.x .leaf (.y .leaf (.z .leaf .leaf)))) (.z (.x (.y .leaf (.z .leaf (.y .leaf .leaf)))
      (.y (.y .leaf .leaf) (.z (.y .leaf .leaf) (.y .leaf .leaf)))) (.x (.y (.z .leaf (.y .leaf
      .leaf)) (.z (.y .leaf (.x .leaf .leaf)) (.y .leaf (.x .leaf .leaf)))) (.y (.y .leaf (.z
      .leaf .leaf)) (.z (.y .leaf .leaf) (.y .leaf .leaf))))))) ?_
  decide +kernel

lemma spring34 : Band.Clear recovers ⟨2199023255552,2748779069440⟩ ⟨1821066133504,2542620639232⟩ ⟨15942918602752,23364622090240⟩ := by
  refine Band.checked
    (.y (.z .leaf (.x .leaf (.y .leaf (.z .leaf (.y .leaf .leaf))))) (.z (.x (.y .leaf (.z .leaf
      .leaf)) (.y (.z .leaf (.x .leaf .leaf)) (.z .leaf (.x .leaf .leaf)))) (.x (.y (.z .leaf (.x
      .leaf .leaf)) (.z .leaf (.x .leaf .leaf))) (.y (.z (.x .leaf .leaf) (.y .leaf .leaf)) (.z
      (.x .leaf .leaf) (.x .leaf .leaf)))))) ?_
  decide +kernel

lemma spring35 : Band.Clear recovers ⟨2748779069440,3298534883328⟩ ⟨1821066133504,2181843386368⟩ ⟨15942918602752,23364622090240⟩ := by
  refine Band.checked
    (.z (.x (.y .leaf (.z .leaf (.y .leaf .leaf))) (.y (.z .leaf (.x .leaf .leaf)) (.z (.y .leaf
      .leaf) (.y .leaf (.x .leaf .leaf))))) (.x (.y (.z .leaf (.z .leaf .leaf)) (.z (.y (.x .leaf
      .leaf) .leaf) (.x (.y .leaf .leaf) (.y .leaf .leaf)))) (.y (.z (.y .leaf .leaf) (.y .leaf
      .leaf)) (.z (.x (.y .leaf .leaf) (.y .leaf .leaf)) (.x (.y .leaf .leaf) (.y .leaf
      .leaf)))))) ?_
  decide +kernel

lemma spring36 : Band.Clear recovers ⟨2748779069440,3298534883328⟩ ⟨2181843386368,2542620639232⟩ ⟨15942918602752,23364622090240⟩ := by
  refine Band.checked
    (.z (.x (.y (.z (.x .leaf .leaf) (.y .leaf .leaf)) (.z (.x .leaf .leaf) (.x .leaf .leaf))) (.y
      (.z (.y .leaf .leaf) (.y .leaf .leaf)) (.z (.x .leaf .leaf) .leaf))) (.x (.y (.z (.y .leaf
      .leaf) (.y .leaf .leaf)) (.z (.x .leaf .leaf) .leaf)) (.y (.z (.x (.y .leaf .leaf) .leaf)
      .leaf) .leaf))) ?_
  decide +kernel

lemma spring37 : Band.Clear recovers ⟨2199023255552,2748779069440⟩ ⟨1821066133504,2181843386368⟩ ⟨23364622090240,30786325577728⟩ := by
  refine Band.checked
    (.z (.x (.y .leaf (.z .leaf (.y .leaf .leaf))) (.y (.z .leaf (.x .leaf (.y .leaf .leaf))) (.z
      (.y .leaf .leaf) (.y (.x .leaf .leaf) .leaf)))) (.x (.y (.z .leaf (.x .leaf (.y .leaf
      .leaf))) (.z (.y .leaf .leaf) (.y .leaf .leaf))) (.y (.z (.x (.y .leaf .leaf) (.y .leaf
      .leaf)) (.x (.y .leaf .leaf) (.y .leaf .leaf))) (.z (.x (.y .leaf .leaf) (.y .leaf .leaf))
      (.x (.y .leaf .leaf) (.y .leaf .leaf)))))) ?_
  decide +kernel

lemma spring38 : Band.Clear recovers ⟨2199023255552,2748779069440⟩ ⟨2181843386368,2542620639232⟩ ⟨23364622090240,30786325577728⟩ := by
  refine Band.checked
    (.z (.x (.y (.z (.x .leaf .leaf) (.x .leaf .leaf)) (.z (.x .leaf .leaf) (.x .leaf .leaf))) (.y
      (.z (.y .leaf .leaf) (.y .leaf .leaf)) (.z (.x .leaf .leaf) .leaf))) (.x (.y (.z (.y .leaf
      .leaf) (.y .leaf .leaf)) (.z (.x .leaf .leaf) .leaf)) (.y (.z (.y .leaf .leaf) .leaf)
      .leaf))) ?_
  decide +kernel

lemma spring39 : Band.Clear recovers ⟨2748779069440,3298534883328⟩ ⟨1821066133504,2181843386368⟩ ⟨23364622090240,27075473833984⟩ := by
  refine Band.checked
    (.x (.y (.z (.x (.y .leaf .leaf) (.y .leaf .leaf)) (.x (.y .leaf .leaf) (.y .leaf .leaf))) (.z
      (.x (.y .leaf .leaf) (.y .leaf .leaf)) (.x (.y .leaf .leaf) (.y .leaf .leaf)))) (.y (.z (.y
      .leaf (.x .leaf .leaf)) (.y .leaf (.x .leaf .leaf))) (.z (.x (.y .leaf .leaf) .leaf)
      .leaf))) ?_
  decide +kernel

lemma spring40 : Band.Clear recovers ⟨2748779069440,3298534883328⟩ ⟨1821066133504,2181843386368⟩ ⟨27075473833984,30786325577728⟩ := by
  refine Band.checked
    (.x (.y (.z (.x (.y .leaf .leaf) (.y .leaf .leaf)) (.x (.y .leaf .leaf) (.y (.z .leaf .leaf)
      .leaf))) (.z (.x (.y .leaf .leaf) .leaf) .leaf)) (.y (.z (.x (.y .leaf .leaf) .leaf) .leaf)
      .leaf)) ?_
  decide +kernel

lemma spring41 : Band.Clear recovers ⟨2748779069440,3298534883328⟩ ⟨2181843386368,2542620639232⟩ ⟨23364622090240,30786325577728⟩ := by
  refine Band.checked
    (.z (.x (.y (.z (.y .leaf .leaf) .leaf) .leaf) .leaf) .leaf) ?_
  decide +kernel

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
