module

public import ThreeBody.SpaceRarityUp1

/-! # Positive second derivative at every stationary point (2/7) -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

lemma spring13 : Band.Clear recovers ⟨1649267441664,2199023255552⟩ ⟨3264175144960,3985729650688⟩ ⟨8521215115264,15942918602752⟩ := by
  refine Band.checked
    (.y (.z (.x (.y (.z (.y .leaf .leaf) (.y .leaf .leaf)) (.z (.x .leaf .leaf) (.y .leaf .leaf)))
      (.y (.z (.y (.x .leaf .leaf) .leaf) (.x (.y .leaf .leaf) (.y .leaf .leaf))) .leaf)) (.x (.y
      (.z (.y .leaf .leaf) (.x .leaf .leaf)) (.z (.y .leaf .leaf) .leaf)) (.y (.z (.x .leaf (.y
      .leaf .leaf)) .leaf) (.z .leaf (.x .leaf .leaf))))) (.z .leaf (.x (.y (.z .leaf (.x .leaf
      .leaf)) .leaf) .leaf))) ?_
  decide +kernel

lemma spring14 : Band.Clear recovers ⟨0,1099511627776⟩ ⟨2542620639232,3264175144960⟩ ⟨15942918602752,30786325577728⟩ := by
  refine Band.checked
    (.x .leaf (.z (.z .leaf .leaf) (.y .leaf (.z (.x .leaf (.y .leaf .leaf)) (.y .leaf .leaf)))))
      ?_
  decide +kernel

lemma spring15 : Band.Clear recovers ⟨0,1099511627776⟩ ⟨3264175144960,3985729650688⟩ ⟨15942918602752,23364622090240⟩ := by
  refine Band.checked
    (.x (.y .leaf (.x .leaf (.z (.y .leaf .leaf) (.y .leaf .leaf)))) (.y (.z (.x (.y .leaf .leaf)
      (.y .leaf .leaf)) (.x (.y .leaf .leaf) (.y .leaf .leaf))) (.z (.x (.y .leaf .leaf) (.y .leaf
      .leaf)) (.x (.y .leaf .leaf) (.y .leaf .leaf))))) ?_
  decide +kernel

lemma spring16 : Band.Clear recovers ⟨0,1099511627776⟩ ⟨3264175144960,3985729650688⟩ ⟨23364622090240,30786325577728⟩ := by
  refine Band.checked
    (.x (.y (.z .leaf (.x .leaf .leaf)) (.z (.x .leaf (.y .leaf .leaf)) (.x .leaf (.y .leaf
      .leaf)))) (.y (.z (.x (.y .leaf .leaf) (.y .leaf .leaf)) (.x (.y .leaf .leaf) (.y .leaf
      .leaf))) (.z (.x (.y .leaf .leaf) (.y .leaf .leaf)) (.x (.y .leaf .leaf) (.y .leaf
      .leaf))))) ?_
  decide +kernel

lemma spring17 : Band.Clear recovers ⟨1099511627776,1649267441664⟩ ⟨2542620639232,3264175144960⟩ ⟨15942918602752,23364622090240⟩ := by
  refine Band.checked
    (.y (.z .leaf (.z .leaf .leaf)) (.z (.x (.y .leaf (.z .leaf .leaf)) (.y (.z .leaf (.x .leaf
      .leaf)) (.z .leaf .leaf))) (.x (.y .leaf (.z .leaf .leaf)) (.y (.z (.x .leaf .leaf) (.x
      .leaf .leaf)) (.z .leaf .leaf))))) ?_
  decide +kernel

lemma spring18 : Band.Clear recovers ⟨1649267441664,2199023255552⟩ ⟨2542620639232,2903397892096⟩ ⟨15942918602752,23364622090240⟩ := by
  refine Band.checked
    (.z (.x (.y .leaf (.z .leaf (.x .leaf .leaf))) (.y (.z .leaf (.x .leaf .leaf)) (.z (.x .leaf
      .leaf) (.x .leaf .leaf)))) (.x (.y (.z .leaf .leaf) (.z (.x .leaf .leaf) (.x .leaf .leaf)))
      (.y (.y .leaf (.z .leaf .leaf)) (.z (.x .leaf .leaf) (.x .leaf .leaf))))) ?_
  decide +kernel

lemma spring19 : Band.Clear recovers ⟨1649267441664,2199023255552⟩ ⟨2903397892096,3264175144960⟩ ⟨15942918602752,23364622090240⟩ := by
  refine Band.checked
    (.z (.x (.y (.z (.y .leaf .leaf) (.y .leaf .leaf)) (.z (.y .leaf .leaf) (.y .leaf .leaf))) (.y
      (.z (.y .leaf (.x .leaf .leaf)) (.y .leaf (.x .leaf .leaf))) (.z (.x (.y .leaf .leaf) .leaf)
      .leaf))) (.x (.y (.z (.y .leaf .leaf) (.y .leaf .leaf)) (.z (.y .leaf .leaf) (.y .leaf
      .leaf))) (.y (.z (.y .leaf .leaf) (.y .leaf .leaf)) .leaf))) ?_
  decide +kernel

lemma spring20 : Band.Clear recovers ⟨1099511627776,1649267441664⟩ ⟨2542620639232,3264175144960⟩ ⟨23364622090240,30786325577728⟩ := by
  refine Band.checked
    (.y (.z (.x .leaf (.y .leaf (.z (.y .leaf .leaf) (.y .leaf .leaf)))) (.x (.y .leaf (.z .leaf
      .leaf)) (.y (.z (.x .leaf .leaf) (.x .leaf .leaf)) (.z (.y .leaf .leaf) (.y .leaf .leaf)))))
      (.z (.x (.y (.z .leaf .leaf) (.z .leaf .leaf)) (.y (.z (.x .leaf .leaf) (.x .leaf .leaf))
      (.z .leaf .leaf))) (.x (.y (.z .leaf .leaf) (.z .leaf .leaf)) (.y (.z (.x .leaf .leaf) (.x
      .leaf .leaf)) (.z .leaf .leaf))))) ?_
  decide +kernel

lemma spring21 : Band.Clear recovers ⟨1649267441664,2199023255552⟩ ⟨2542620639232,3264175144960⟩ ⟨23364622090240,30786325577728⟩ := by
  refine Band.checked
    (.y (.z (.x (.y (.y .leaf (.z .leaf .leaf)) (.z (.x .leaf .leaf) (.x .leaf .leaf))) (.y (.y
      .leaf (.z .leaf .leaf)) (.z (.x .leaf .leaf) (.x .leaf .leaf)))) (.x (.y (.z (.x .leaf
      .leaf) (.x .leaf .leaf)) (.z (.y .leaf .leaf) (.y .leaf .leaf))) (.y (.z (.x .leaf .leaf)
      (.x .leaf .leaf)) .leaf))) (.z (.x (.y (.z (.y .leaf .leaf) (.y .leaf .leaf)) (.z .leaf
      .leaf)) .leaf) (.z .leaf .leaf))) ?_
  decide +kernel

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
