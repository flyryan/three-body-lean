module

public import ThreeBody.SpaceRaritySigns

/-! # Positive second derivative at every stationary point (1/7) -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

lemma spring1 : Band.Clear recovers ⟨0,2199023255552⟩ ⟨1099511627776,2542620639232⟩ ⟨1099511627776,15942918602752⟩ := by
  refine Band.checked
    (.z .leaf .leaf) ?_
  decide +kernel

lemma spring2 : Band.Clear recovers ⟨0,1099511627776⟩ ⟨1099511627776,2542620639232⟩ ⟨15942918602752,30786325577728⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma spring3 : Band.Clear recovers ⟨1099511627776,2199023255552⟩ ⟨1099511627776,1821066133504⟩ ⟨15942918602752,30786325577728⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma spring4 : Band.Clear recovers ⟨1099511627776,2199023255552⟩ ⟨1821066133504,2542620639232⟩ ⟨15942918602752,30786325577728⟩ := by
  refine Band.checked
    (.z (.x .leaf (.y .leaf (.z .leaf (.x .leaf (.y .leaf (.z .leaf .leaf)))))) (.x (.y .leaf (.z
      .leaf (.x .leaf (.z .leaf .leaf)))) (.y (.z .leaf (.x .leaf (.y .leaf (.z .leaf (.x .leaf
      .leaf))))) (.z (.x (.y .leaf (.z .leaf .leaf)) (.y (.z .leaf (.x .leaf .leaf)) (.z .leaf (.x
      .leaf .leaf)))) (.x (.y (.z .leaf (.x .leaf .leaf)) (.z (.x .leaf .leaf) (.x .leaf .leaf)))
      (.y (.z (.x .leaf .leaf) (.x .leaf .leaf)) (.z (.x .leaf .leaf) (.x .leaf .leaf)))))))) ?_
  decide +kernel

lemma spring5 : Band.Clear recovers ⟨0,1099511627776⟩ ⟨2542620639232,3264175144960⟩ ⟨1099511627776,15942918602752⟩ := by
  refine Band.checked
    (.z .leaf .leaf) ?_
  decide +kernel

lemma spring6 : Band.Clear recovers ⟨0,1099511627776⟩ ⟨3264175144960,3985729650688⟩ ⟨1099511627776,15942918602752⟩ := by
  refine Band.checked
    (.z (.x (.y .leaf (.z (.z .leaf (.x .leaf .leaf)) (.x .leaf (.y .leaf .leaf)))) (.y (.z (.x
      .leaf (.y .leaf .leaf)) (.x .leaf (.y .leaf .leaf))) (.z (.z .leaf (.x .leaf (.y .leaf
      .leaf))) (.x (.y .leaf .leaf) (.y .leaf .leaf))))) (.x (.y .leaf (.z (.x .leaf (.y .leaf
      .leaf)) (.x .leaf (.y .leaf .leaf)))) (.y (.z (.x .leaf (.y .leaf .leaf)) (.x .leaf (.y
      .leaf .leaf))) (.z (.x (.y .leaf .leaf) (.y .leaf .leaf)) (.x (.y .leaf .leaf) (.y .leaf
      .leaf)))))) ?_
  decide +kernel

lemma spring7 : Band.Clear recovers ⟨1099511627776,2199023255552⟩ ⟨2542620639232,3264175144960⟩ ⟨1099511627776,8521215115264⟩ := by
  refine Band.checked
    (.x (.y .leaf (.x .leaf (.y .leaf (.z (.z .leaf .leaf) (.z .leaf .leaf))))) (.y (.z .leaf
      .leaf) (.z (.x (.y .leaf (.z .leaf (.y .leaf .leaf))) (.y (.z (.x .leaf .leaf) (.x .leaf
      .leaf)) (.z .leaf (.x (.y .leaf .leaf) (.y .leaf .leaf))))) (.x (.y (.z .leaf .leaf) (.z (.y
      .leaf .leaf) (.y .leaf .leaf))) (.y (.z (.x .leaf .leaf) (.x .leaf .leaf)) (.z (.x (.y .leaf
      .leaf) (.y .leaf .leaf)) (.x (.y .leaf .leaf) (.y .leaf .leaf)))))))) ?_
  decide +kernel

lemma spring8 : Band.Clear recovers ⟨1099511627776,1649267441664⟩ ⟨2542620639232,3264175144960⟩ ⟨8521215115264,15942918602752⟩ := by
  refine Band.checked
    (.y .leaf (.z (.x .leaf (.y .leaf (.z .leaf .leaf))) (.x .leaf (.y .leaf (.z .leaf .leaf)))))
      ?_
  decide +kernel

lemma spring9 : Band.Clear recovers ⟨1649267441664,2199023255552⟩ ⟨2542620639232,2903397892096⟩ ⟨8521215115264,15942918602752⟩ := by
  refine Band.checked
    (.z (.x .leaf (.y .leaf (.z .leaf .leaf))) (.x .leaf (.y .leaf (.z (.x .leaf .leaf) (.x .leaf
      .leaf))))) ?_
  decide +kernel

lemma spring10 : Band.Clear recovers ⟨1649267441664,2199023255552⟩ ⟨2903397892096,3264175144960⟩ ⟨8521215115264,15942918602752⟩ := by
  refine Band.checked
    (.z (.x (.y (.z .leaf (.y .leaf .leaf)) (.z (.y .leaf .leaf) (.y .leaf .leaf))) (.y (.z (.x
      .leaf .leaf) (.x .leaf .leaf)) (.z (.x (.y .leaf .leaf) (.y .leaf .leaf)) (.x (.y .leaf
      .leaf) (.y .leaf .leaf))))) (.x (.y (.z (.y .leaf .leaf) (.y .leaf .leaf)) (.z (.y .leaf
      .leaf) (.y .leaf .leaf))) (.y (.z (.x (.y .leaf .leaf) .leaf) (.y .leaf (.x .leaf .leaf)))
      (.z (.x (.y .leaf .leaf) (.y .leaf .leaf)) (.x (.y .leaf .leaf) .leaf))))) ?_
  decide +kernel

lemma spring11 : Band.Clear recovers ⟨1099511627776,2199023255552⟩ ⟨3264175144960,3985729650688⟩ ⟨1099511627776,8521215115264⟩ := by
  refine Band.checked
    (.x (.y (.z (.z .leaf (.x (.y .leaf .leaf) (.y .leaf .leaf))) (.x (.y .leaf (.z .leaf .leaf))
      (.y (.z .leaf .leaf) (.z .leaf .leaf)))) (.y (.x (.z (.z .leaf .leaf) (.z .leaf .leaf))
      .leaf) .leaf)) (.y (.z (.x (.y (.z .leaf (.y .leaf .leaf)) .leaf) .leaf) (.x (.y (.z (.y
      .leaf .leaf) (.y .leaf .leaf)) (.z .leaf (.x .leaf .leaf))) (.y (.x (.y (.z .leaf .leaf)
      .leaf) .leaf) .leaf))) .leaf)) ?_
  decide +kernel

lemma spring12 : Band.Clear recovers ⟨1099511627776,1649267441664⟩ ⟨3264175144960,3985729650688⟩ ⟨8521215115264,15942918602752⟩ := by
  refine Band.checked
    (.y (.z (.x (.y (.z .leaf .leaf) (.z .leaf .leaf)) (.y (.z .leaf .leaf) (.z .leaf .leaf))) (.x
      (.y (.z .leaf .leaf) (.z .leaf .leaf)) (.y (.z .leaf .leaf) (.z .leaf .leaf)))) (.z (.x (.y
      (.z .leaf .leaf) (.z .leaf .leaf)) (.y (.z .leaf .leaf) .leaf)) (.x (.y (.z .leaf .leaf) (.z
      .leaf .leaf)) (.y (.z .leaf .leaf) .leaf)))) ?_
  decide +kernel

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
