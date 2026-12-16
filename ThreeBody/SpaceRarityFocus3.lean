module

public import ThreeBody.SpaceRarityFocus2

/-! # Strict localization of possible exceptions (3/6) -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

lemma focus13 : Band.Clear (Hull.apply Hull.discard) ⟨549755813888,1099511627776⟩ ⟨3848290697216,4123168604160⟩ ⟨9895604649984,13194139533312⟩ := by
  refine Band.checked
    (.y (.y .leaf (.y .leaf (.x (.y .leaf (.z (.x (.y .leaf (.z (.x .leaf .leaf) (.z .leaf
      .leaf))) .leaf) (.x (.z (.z .leaf .leaf) .leaf) .leaf))) (.x (.z (.z .leaf (.x .leaf .leaf))
      .leaf) .leaf)))) (.x (.z (.y (.x (.z (.y (.x (.z .leaf .leaf) .leaf) .leaf) (.x (.y .leaf
      .leaf) .leaf)) (.z (.y (.x .leaf .leaf) (.x (.z .leaf .leaf) .leaf)) (.y .leaf (.x .leaf
      .leaf)))) (.x (.z (.y (.x .leaf (.z .leaf .leaf)) (.x .leaf .leaf)) (.y .leaf (.x .leaf
      .leaf))) .leaf)) (.y (.x (.z (.x (.y .leaf .leaf) .leaf) (.y (.x .leaf .leaf) (.x .leaf
      .leaf))) .leaf) (.x (.z .leaf .leaf) (.x (.z (.y .leaf .leaf) .leaf) .leaf)))) (.z .leaf (.y
      (.x (.z (.y (.x .leaf .leaf) .leaf) .leaf) .leaf) .leaf)))) ?_
  decide +kernel

lemma focus14 : Band.Clear (Hull.apply Hull.discard) ⟨0,1099511627776⟩ ⟨4123168604160,4398046511104⟩ ⟨6597069766656,13194139533312⟩ := by
  refine Band.checked
    (.x (.z (.y (.x (.z .leaf .leaf) (.z (.x (.y .leaf .leaf) .leaf) (.y (.x .leaf (.z (.y .leaf
      .leaf) .leaf)) (.x .leaf .leaf)))) (.x (.z .leaf .leaf) .leaf)) (.y (.x (.z .leaf .leaf) (.z
      (.y (.z .leaf .leaf) (.z .leaf .leaf)) (.x .leaf (.y (.z .leaf .leaf) (.z .leaf .leaf)))))
      (.x .leaf (.x (.z .leaf .leaf) .leaf)))) (.z .leaf (.y (.x (.y (.x (.z (.x .leaf .leaf) (.z
      (.y (.x .leaf .leaf) .leaf) (.y .leaf .leaf))) .leaf) .leaf) .leaf) .leaf))) ?_
  decide +kernel

lemma focus15 : Band.Clear (Hull.apply Hull.discard) ⟨1099511627776,2199023255552⟩ ⟨3848290697216,4398046511104⟩ ⟨0,13194139533312⟩ := by
  refine Band.checked
    (.z .leaf (.y (.x (.z .leaf (.y (.y .leaf .leaf) .leaf)) .leaf) .leaf)) ?_
  decide +kernel

lemma focus16 : Band.Clear (Hull.apply Hull.discard) ⟨0,1099511627776⟩ ⟨3848290697216,4123168604160⟩ ⟨13194139533312,19791209299968⟩ := by
  refine Band.checked
    (.x (.z (.y (.x .leaf (.y .leaf (.z (.z .leaf .leaf) .leaf))) (.x (.z .leaf .leaf) (.z (.x
      .leaf (.y (.z .leaf .leaf) (.z .leaf .leaf))) (.y .leaf .leaf)))) (.y (.x .leaf (.y .leaf
      (.z .leaf .leaf))) (.x .leaf (.z (.y .leaf .leaf) (.y .leaf .leaf))))) (.z (.y (.y .leaf (.y
      .leaf (.x (.y .leaf (.z (.x (.z .leaf .leaf) .leaf) (.x (.z .leaf .leaf) .leaf))) .leaf)))
      (.x (.z (.x (.y (.z (.y (.z .leaf .leaf) .leaf) (.y .leaf .leaf)) (.z .leaf .leaf)) .leaf)
      (.x (.y (.z (.y .leaf .leaf) (.y .leaf .leaf)) (.z .leaf .leaf)) .leaf)) (.z (.y (.x .leaf
      (.z .leaf .leaf)) (.x (.z .leaf .leaf) .leaf)) (.x .leaf .leaf)))) (.y (.y .leaf (.x (.y
      .leaf (.y .leaf (.z (.x .leaf .leaf) (.x .leaf .leaf)))) .leaf)) (.x (.z (.x (.y (.z .leaf
      .leaf) (.z .leaf .leaf)) .leaf) (.x (.y (.z .leaf .leaf) (.z .leaf .leaf)) .leaf)) .leaf))))
      ?_
  decide +kernel

lemma focus17 : Band.Clear (Hull.apply Hull.discard) ⟨0,1099511627776⟩ ⟨4123168604160,4398046511104⟩ ⟨13194139533312,19791209299968⟩ := by
  refine Band.checked
    (.x (.z (.y (.x .leaf (.z (.y .leaf .leaf) (.y .leaf .leaf))) (.x .leaf (.z (.y .leaf .leaf)
      (.y .leaf .leaf)))) (.y (.x .leaf (.z (.y .leaf .leaf) (.y .leaf .leaf))) (.x .leaf (.z (.y
      .leaf .leaf) .leaf)))) (.z (.y (.x (.z (.y (.x .leaf (.z .leaf .leaf)) (.x (.x .leaf .leaf)
      .leaf)) (.y .leaf (.x .leaf .leaf))) .leaf) (.x (.z .leaf (.y (.x (.z .leaf .leaf) .leaf)
      .leaf)) .leaf)) (.y (.x (.z .leaf .leaf) (.z (.y .leaf .leaf) .leaf)) (.x (.z (.x .leaf
      .leaf) .leaf) .leaf)))) ?_
  decide +kernel

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
