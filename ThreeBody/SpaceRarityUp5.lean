module

public import ThreeBody.SpaceRarityUp4

/-! # Positive second derivative at every stationary point (5/7) -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

lemma spring42 : Band.Clear recovers ⟨3298534883328,4398046511104⟩ ⟨1099511627776,1821066133504⟩ ⟨15942918602752,23364622090240⟩ := by
  refine Band.checked
    (.x (.y (.z .leaf .leaf) (.z (.y .leaf (.x (.z .leaf .leaf) (.z .leaf .leaf))) (.x (.y .leaf
      (.y .leaf (.z .leaf .leaf))) (.y (.z .leaf .leaf) (.y .leaf .leaf))))) (.y (.z (.x .leaf (.y
      .leaf .leaf)) (.y .leaf (.x .leaf .leaf))) (.z (.x (.y .leaf (.z .leaf .leaf)) (.y .leaf (.z
      .leaf .leaf))) (.x (.y (.z .leaf .leaf) (.z .leaf .leaf)) (.y (.z .leaf .leaf) .leaf))))) ?_
  decide +kernel

lemma spring43 : Band.Clear recovers ⟨3298534883328,3848290697216⟩ ⟨1099511627776,1821066133504⟩ ⟨23364622090240,30786325577728⟩ := by
  refine Band.checked
    (.y (.z (.y .leaf (.y .leaf .leaf)) (.x (.y .leaf (.z .leaf .leaf)) (.y .leaf (.z .leaf
      .leaf)))) (.z (.x (.y (.z .leaf .leaf) (.z (.y .leaf .leaf) (.y .leaf .leaf))) (.y (.z .leaf
      .leaf) (.z (.x .leaf .leaf) .leaf))) (.x (.y (.y .leaf (.z .leaf .leaf)) (.z (.y .leaf
      .leaf) .leaf)) (.y (.y .leaf .leaf) .leaf)))) ?_
  decide +kernel

lemma spring44 : Band.Clear recovers ⟨3848290697216,4398046511104⟩ ⟨1099511627776,1821066133504⟩ ⟨23364622090240,30786325577728⟩ := by
  refine Band.checked
    (.y (.z (.x (.y .leaf (.z .leaf .leaf)) (.y .leaf (.z .leaf .leaf))) (.x (.y .leaf (.z .leaf
      .leaf)) (.y .leaf .leaf))) (.z (.x (.y (.z .leaf .leaf) .leaf) .leaf) .leaf)) ?_
  decide +kernel

lemma spring45 : Band.Clear recovers ⟨3298534883328,4398046511104⟩ ⟨1821066133504,2542620639232⟩ ⟨15942918602752,23364622090240⟩ := by
  refine Band.checked
    (.x (.y (.z (.x (.y (.z (.x .leaf .leaf) (.y .leaf .leaf)) (.z (.y .leaf .leaf) (.y .leaf
      .leaf))) (.y (.z .leaf (.x .leaf .leaf)) (.z (.y .leaf .leaf) .leaf))) (.x (.y (.z (.y .leaf
      .leaf) (.y .leaf .leaf)) (.z (.y .leaf .leaf) .leaf)) (.y (.z (.y .leaf .leaf) (.y .leaf
      .leaf)) .leaf))) (.z (.x (.y (.z (.y .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) (.z (.y (.x
      (.y (.z .leaf .leaf) .leaf) .leaf) (.x .leaf (.y .leaf .leaf))) .leaf)) ?_
  decide +kernel

lemma spring46 : Band.Clear recovers ⟨3298534883328,4398046511104⟩ ⟨1821066133504,2542620639232⟩ ⟨23364622090240,30786325577728⟩ := by
  refine Band.checked
    (.x (.y (.z (.x (.y (.z (.y .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) ?_
  decide +kernel

lemma spring47 : Band.Clear recovers ⟨2199023255552,2748779069440⟩ ⟨2542620639232,2903397892096⟩ ⟨1099511627776,8521215115264⟩ := by
  refine Band.checked
    (.z (.x (.y .leaf (.z (.x .leaf .leaf) (.x .leaf .leaf))) (.y (.x .leaf (.z .leaf .leaf)) (.z
      (.x .leaf .leaf) (.x .leaf .leaf)))) (.x (.y .leaf (.z (.x .leaf .leaf) (.x .leaf .leaf)))
      (.y (.z (.x .leaf .leaf) (.x .leaf .leaf)) (.z (.x .leaf .leaf) (.x .leaf .leaf))))) ?_
  decide +kernel

lemma spring48 : Band.Clear recovers ⟨2199023255552,2748779069440⟩ ⟨2903397892096,3264175144960⟩ ⟨1099511627776,8521215115264⟩ := by
  refine Band.checked
    (.z (.x (.y (.z (.x .leaf .leaf) (.x .leaf .leaf)) (.x .leaf .leaf)) (.y (.x (.z .leaf .leaf)
      .leaf) .leaf)) (.x (.y (.z (.x .leaf .leaf) (.x .leaf .leaf)) (.x (.y (.z .leaf .leaf)
      .leaf) .leaf)) (.y (.z (.y .leaf .leaf) (.y .leaf (.x .leaf .leaf))) .leaf))) ?_
  decide +kernel

lemma spring49 : Band.Clear recovers ⟨2748779069440,3298534883328⟩ ⟨2542620639232,3264175144960⟩ ⟨1099511627776,8521215115264⟩ := by
  refine Band.checked
    (.y (.z (.x (.y (.z (.x .leaf .leaf) (.x .leaf .leaf)) (.x (.z .leaf .leaf) .leaf)) (.y (.z
      (.x .leaf .leaf) (.y .leaf .leaf)) .leaf)) (.x (.y (.z (.x .leaf .leaf) (.x .leaf .leaf))
      (.z (.x .leaf (.y .leaf .leaf)) (.x .leaf (.y .leaf .leaf)))) (.y (.z (.y .leaf .leaf) (.y
      .leaf .leaf)) .leaf))) .leaf) ?_
  decide +kernel

lemma spring50 : Band.Clear recovers ⟨2199023255552,2748779069440⟩ ⟨2542620639232,2903397892096⟩ ⟨8521215115264,15942918602752⟩ := by
  refine Band.checked
    (.z (.x (.y (.z .leaf .leaf) (.z (.x .leaf .leaf) (.x .leaf .leaf))) (.y (.z (.x .leaf .leaf)
      (.x .leaf .leaf)) (.z (.x .leaf .leaf) (.x .leaf .leaf)))) (.x (.y (.y .leaf (.z .leaf
      .leaf)) (.z (.x .leaf .leaf) (.x .leaf .leaf))) (.y (.z (.x .leaf .leaf) (.x .leaf .leaf))
      (.z (.x .leaf .leaf) (.x .leaf .leaf))))) ?_
  decide +kernel

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
