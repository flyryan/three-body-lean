module

public import ThreeBody.SpaceRarityFocus1

/-! # Strict localization of possible exceptions (2/6) -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

lemma focus8 : Band.Clear (Hull.apply Hull.discard) ⟨0,549755813888⟩ ⟨3848290697216,4123168604160⟩ ⟨0,6597069766656⟩ := by
  refine Band.checked
    (.z (.y (.y .leaf (.y .leaf (.x (.z .leaf .leaf) (.y .leaf (.z (.x (.z .leaf .leaf) .leaf) (.x
      .leaf (.z .leaf (.x .leaf .leaf)))))))) (.x (.z (.y .leaf .leaf) (.y .leaf .leaf)) (.z (.y
      (.x (.y (.z .leaf .leaf) .leaf) .leaf) .leaf) (.y (.x (.z .leaf .leaf) .leaf) (.x (.z .leaf
      .leaf) .leaf))))) (.y (.x .leaf (.y .leaf (.y .leaf (.y .leaf (.z (.x .leaf (.y .leaf (.z
      (.x .leaf .leaf) (.x .leaf .leaf)))) (.x .leaf (.z (.z .leaf .leaf) .leaf))))))) (.x (.z (.y
      .leaf .leaf) .leaf) (.z (.y (.x (.z .leaf .leaf) (.z (.y (.x .leaf .leaf) .leaf) (.x (.y
      .leaf .leaf) .leaf))) (.x (.z .leaf .leaf) .leaf)) (.y (.x (.z .leaf .leaf) (.z (.y (.z
      .leaf .leaf) (.x .leaf .leaf)) (.y (.z .leaf .leaf) (.z .leaf .leaf)))) (.x (.z .leaf .leaf)
      (.z .leaf (.x .leaf .leaf)))))))) ?_
  decide +kernel

lemma focus9 : Band.Clear (Hull.apply Hull.discard) ⟨549755813888,1099511627776⟩ ⟨3848290697216,4123168604160⟩ ⟨0,6597069766656⟩ := by
  refine Band.checked
    (.z (.y (.x (.y .leaf (.x .leaf .leaf)) .leaf) .leaf) (.y (.y .leaf (.x (.y .leaf (.x (.y
      .leaf (.z .leaf (.x (.z .leaf (.x (.z .leaf .leaf) .leaf)) .leaf))) .leaf)) .leaf)) (.x (.z
      .leaf (.y (.x (.z .leaf (.y (.x (.z .leaf (.y (.x .leaf .leaf) .leaf)) .leaf) .leaf)) .leaf)
      .leaf)) .leaf))) ?_
  decide +kernel

lemma focus10 : Band.Clear (Hull.apply Hull.discard) ⟨0,1099511627776⟩ ⟨4123168604160,4398046511104⟩ ⟨0,6597069766656⟩ := by
  refine Band.checked
    (.x (.z (.y (.x (.z .leaf .leaf) .leaf) .leaf) (.y (.x (.z .leaf .leaf) (.z .leaf (.y (.x
      .leaf .leaf) .leaf))) (.x (.z .leaf .leaf) .leaf))) .leaf) ?_
  decide +kernel

lemma focus11 : Band.Clear (Hull.apply Hull.discard) ⟨0,549755813888⟩ ⟨3848290697216,4123168604160⟩ ⟨6597069766656,13194139533312⟩ := by
  refine Band.checked
    (.z (.y (.x .leaf (.y .leaf (.y .leaf (.y .leaf (.z (.z .leaf .leaf) (.z .leaf .leaf)))))) (.x
      (.z .leaf .leaf) (.z (.y (.x .leaf (.z (.y (.z .leaf .leaf) .leaf) (.y .leaf .leaf))) (.x
      .leaf (.z (.y .leaf .leaf) (.y .leaf .leaf)))) (.y (.x .leaf (.z (.y .leaf .leaf) (.y .leaf
      .leaf))) (.x .leaf (.z (.y .leaf .leaf) (.y .leaf .leaf))))))) (.y (.x .leaf (.y .leaf (.x
      .leaf (.y .leaf (.z (.z .leaf .leaf) .leaf))))) (.x (.z .leaf .leaf) (.z (.y (.x .leaf (.z
      (.y .leaf .leaf) .leaf)) (.z .leaf .leaf)) (.y (.z .leaf .leaf) (.z .leaf .leaf)))))) ?_
  decide +kernel

lemma focus12 : Band.Clear (Hull.apply Hull.discard) ⟨549755813888,1099511627776⟩ ⟨3848290697216,4123168604160⟩ ⟨6597069766656,9895604649984⟩ := by
  refine Band.checked
    (.y (.y .leaf (.y .leaf (.x (.y .leaf (.z (.x (.y .leaf (.z (.x (.z .leaf .leaf) .leaf) (.x
      (.z .leaf .leaf) (.x .leaf .leaf)))) .leaf) (.x (.y .leaf (.z (.x .leaf .leaf) (.x .leaf
      .leaf))) (.x (.z (.x .leaf .leaf) .leaf) .leaf)))) .leaf))) (.x (.z (.y (.x (.z (.y (.x (.z
      (.y .leaf .leaf) (.y .leaf .leaf)) .leaf) .leaf) (.y (.x (.z (.y .leaf .leaf) (.y .leaf
      .leaf)) (.z .leaf (.y (.x .leaf .leaf) .leaf))) (.x (.z .leaf .leaf) .leaf))) .leaf) .leaf)
      (.y (.x (.z (.y (.x (.z .leaf .leaf) (.z (.x (.y .leaf .leaf) .leaf) (.x .leaf .leaf))) (.x
      (.z .leaf .leaf) .leaf)) (.y (.x (.z .leaf .leaf) .leaf) (.x .leaf (.x .leaf .leaf)))) (.z
      .leaf (.y (.x (.x .leaf .leaf) .leaf) .leaf))) (.x (.y (.x (.z .leaf (.z .leaf .leaf))
      .leaf) .leaf) .leaf))) .leaf)) ?_
  decide +kernel

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
