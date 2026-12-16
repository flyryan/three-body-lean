module

public import ThreeBody.SpaceRarityUp2

/-! # Positive second derivative at every stationary point (3/7) -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

lemma spring22 : Band.Clear recovers ⟨1099511627776,2199023255552⟩ ⟨3264175144960,3985729650688⟩ ⟨15942918602752,23364622090240⟩ := by
  refine Band.checked
    (.x (.y (.z (.x (.y (.z .leaf .leaf) (.z .leaf .leaf)) (.y (.z .leaf .leaf) (.z .leaf .leaf)))
      (.x (.y (.z .leaf .leaf) (.z .leaf .leaf)) (.y (.z .leaf .leaf) (.z .leaf .leaf)))) (.z (.x
      (.y (.z .leaf .leaf) .leaf) (.y .leaf (.y .leaf .leaf))) (.x (.z .leaf .leaf) .leaf))) (.y
      (.z (.x (.y (.z (.x .leaf .leaf) .leaf) .leaf) .leaf) .leaf) (.z (.x (.y .leaf .leaf) .leaf)
      (.x .leaf .leaf)))) ?_
  decide +kernel

lemma spring23 : Band.Clear recovers ⟨1099511627776,2199023255552⟩ ⟨3264175144960,3985729650688⟩ ⟨23364622090240,30786325577728⟩ := by
  refine Band.checked
    (.x (.y (.z (.x (.y (.z .leaf .leaf) (.z .leaf .leaf)) (.y (.z .leaf .leaf) .leaf)) (.x (.y
      (.z .leaf .leaf) .leaf) .leaf)) (.z .leaf .leaf)) .leaf) ?_
  decide +kernel

lemma spring24 : Band.Clear recovers ⟨2199023255552,3298534883328⟩ ⟨1099511627776,1821066133504⟩ ⟨1099511627776,15942918602752⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma spring25 : Band.Clear recovers ⟨2199023255552,3298534883328⟩ ⟨1821066133504,2542620639232⟩ ⟨1099511627776,8521215115264⟩ := by
  refine Band.checked
    (.y .leaf (.x (.z .leaf .leaf) (.z (.x (.y .leaf (.z .leaf .leaf)) (.y (.z .leaf .leaf) (.z
      (.x .leaf .leaf) (.x .leaf .leaf)))) (.x (.y .leaf (.z .leaf .leaf)) (.y (.z .leaf (.x .leaf
      .leaf)) (.z (.x .leaf .leaf) (.x .leaf .leaf))))))) ?_
  decide +kernel

lemma spring26 : Band.Clear recovers ⟨2199023255552,3298534883328⟩ ⟨1821066133504,2542620639232⟩ ⟨8521215115264,15942918602752⟩ := by
  refine Band.checked
    (.x (.y .leaf (.y .leaf (.z .leaf (.x .leaf (.z .leaf .leaf))))) (.y (.z .leaf (.x .leaf (.y
      .leaf (.z .leaf (.y .leaf .leaf))))) (.z (.x (.y .leaf (.z .leaf .leaf)) (.y (.z (.x .leaf
      .leaf) (.x .leaf .leaf)) (.z (.x .leaf .leaf) (.x .leaf .leaf)))) (.x (.y (.z .leaf (.x
      .leaf .leaf)) (.z .leaf (.x .leaf .leaf))) (.y (.z (.y .leaf .leaf) (.y .leaf .leaf)) (.z
      (.x .leaf .leaf) (.y .leaf .leaf))))))) ?_
  decide +kernel

lemma spring27 : Band.Clear recovers ⟨3298534883328,4398046511104⟩ ⟨1099511627776,1821066133504⟩ ⟨1099511627776,15942918602752⟩ := by
  refine Band.checked
    (.z (.x .leaf (.y .leaf (.y .leaf (.z .leaf .leaf)))) (.x (.y .leaf (.z .leaf (.x .leaf (.y
      .leaf (.z .leaf .leaf))))) (.y (.z .leaf .leaf) (.z (.y .leaf (.x .leaf .leaf)) (.x (.y
      .leaf .leaf) (.y .leaf .leaf)))))) ?_
  decide +kernel

lemma spring28 : Band.Clear recovers ⟨3298534883328,4398046511104⟩ ⟨1821066133504,2542620639232⟩ ⟨1099511627776,8521215115264⟩ := by
  refine Band.checked
    (.x (.y (.z (.x .leaf (.y .leaf .leaf)) (.y .leaf (.z .leaf .leaf))) (.z (.x (.y (.z (.x .leaf
      .leaf) (.x .leaf .leaf)) (.z (.y .leaf .leaf) (.y .leaf .leaf))) (.y (.z .leaf .leaf)
      .leaf)) (.x (.y (.z (.x .leaf .leaf) (.x .leaf .leaf)) (.z (.y .leaf .leaf) (.y .leaf
      .leaf))) (.y (.z .leaf .leaf) (.x (.y (.z .leaf .leaf) .leaf) .leaf))))) (.y (.z (.y .leaf
      .leaf) (.y .leaf .leaf)) (.x (.y (.x (.z .leaf (.z .leaf .leaf)) .leaf) .leaf) .leaf))) ?_
  decide +kernel

lemma spring29 : Band.Clear recovers ⟨3298534883328,3848290697216⟩ ⟨1821066133504,2181843386368⟩ ⟨8521215115264,15942918602752⟩ := by
  refine Band.checked
    (.z (.x (.y .leaf (.z .leaf (.x .leaf .leaf))) (.y (.z .leaf .leaf) (.z .leaf .leaf))) (.x (.y
      (.z .leaf (.x .leaf .leaf)) (.z (.y .leaf .leaf) (.y .leaf .leaf))) (.y (.z .leaf .leaf) (.z
      .leaf (.x .leaf .leaf))))) ?_
  decide +kernel

lemma spring30 : Band.Clear recovers ⟨3298534883328,3848290697216⟩ ⟨2181843386368,2542620639232⟩ ⟨8521215115264,15942918602752⟩ := by
  refine Band.checked
    (.z (.x (.y (.z (.y .leaf .leaf) (.y .leaf .leaf)) (.z (.y .leaf .leaf) (.y .leaf .leaf))) (.y
      (.z .leaf .leaf) (.z (.y .leaf .leaf) (.y .leaf .leaf)))) (.x (.y (.z (.y .leaf .leaf) (.y
      .leaf .leaf)) (.z (.x .leaf .leaf) .leaf)) (.y (.z (.y .leaf .leaf) .leaf) .leaf))) ?_
  decide +kernel

lemma spring31 : Band.Clear recovers ⟨3848290697216,4398046511104⟩ ⟨1821066133504,2542620639232⟩ ⟨8521215115264,15942918602752⟩ := by
  refine Band.checked
    (.y (.z (.x (.y .leaf (.z .leaf .leaf)) (.y .leaf .leaf)) (.x (.y (.z .leaf .leaf) (.z .leaf
      .leaf)) (.y (.z .leaf .leaf) .leaf))) (.z (.x (.y (.z .leaf .leaf) .leaf) .leaf) (.x (.y
      .leaf (.z .leaf .leaf)) (.y (.z .leaf .leaf) .leaf)))) ?_
  decide +kernel

lemma spring32 : Band.Clear recovers ⟨2199023255552,3298534883328⟩ ⟨1099511627776,1821066133504⟩ ⟨15942918602752,23364622090240⟩ := by
  refine Band.checked
    (.x .leaf (.y .leaf (.z .leaf (.x .leaf (.y .leaf (.z .leaf .leaf)))))) ?_
  decide +kernel

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
