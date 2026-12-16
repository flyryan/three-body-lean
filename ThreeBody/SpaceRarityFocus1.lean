module

public import ThreeBody.SpaceRarityTest

/-! # Strict localization of possible exceptions (1/6) -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

lemma focus1 : Band.Clear (Hull.apply Hull.discard) ⟨0,4398046511104⟩ ⟨0,2199023255552⟩ ⟨0,26388279066624⟩ := by
  refine Band.checked
    (.y (.x .leaf (.z .leaf (.y .leaf (.x .leaf (.z .leaf (.y .leaf (.x .leaf .leaf))))))) (.y (.x
      .leaf (.y (.z .leaf (.x .leaf (.y (.z .leaf (.x .leaf .leaf)) .leaf))) .leaf)) .leaf)) ?_
  decide +kernel

lemma focus2 : Band.Clear (Hull.apply Hull.discard) ⟨0,4398046511104⟩ ⟨0,1099511627776⟩ ⟨26388279066624,52776558133248⟩ := by
  refine Band.checked
    (.x (.z .leaf (.y .leaf (.x .leaf (.z (.y .leaf (.x .leaf (.z .leaf .leaf))) (.y (.x .leaf
      .leaf) (.y .leaf .leaf)))))) (.z (.y (.x .leaf (.z .leaf .leaf)) (.x (.z .leaf (.y .leaf (.x
      .leaf .leaf))) (.z (.y .leaf .leaf) (.y .leaf .leaf)))) (.y (.x (.z .leaf (.y .leaf .leaf))
      .leaf) (.x (.z (.y .leaf .leaf) (.y .leaf .leaf)) (.z .leaf .leaf))))) ?_
  decide +kernel

lemma focus3 : Band.Clear (Hull.apply Hull.discard) ⟨0,2199023255552⟩ ⟨1099511627776,2199023255552⟩ ⟨26388279066624,52776558133248⟩ := by
  refine Band.checked
    (.z (.x .leaf (.y (.z .leaf (.y .leaf (.x .leaf (.z .leaf (.y .leaf .leaf))))) (.z (.x .leaf
      (.y .leaf (.z .leaf (.y (.x .leaf (.z .leaf (.y .leaf .leaf))) (.x (.z .leaf .leaf) (.z (.x
      .leaf (.y .leaf .leaf)) (.y .leaf .leaf))))))) (.y (.x (.z .leaf .leaf) (.z (.x .leaf (.y
      (.z .leaf .leaf) (.z .leaf .leaf))) (.y .leaf .leaf))) (.x (.z (.z .leaf .leaf) (.x .leaf
      (.y (.z .leaf .leaf) .leaf))) (.z (.y (.y .leaf .leaf) (.y .leaf .leaf)) (.y .leaf
      .leaf))))))) (.y (.x (.z .leaf (.y .leaf (.x .leaf (.z .leaf .leaf)))) (.z (.y (.x .leaf (.y
      .leaf .leaf)) (.x (.z .leaf (.y .leaf .leaf)) (.y .leaf .leaf))) (.y (.z .leaf .leaf)
      .leaf))) (.x (.z (.y .leaf (.x .leaf (.z .leaf (.y .leaf .leaf)))) (.x .leaf (.y (.z .leaf
      .leaf) .leaf))) (.z (.y (.x (.z (.y .leaf .leaf) (.y .leaf .leaf)) (.y .leaf .leaf)) (.z (.y
      .leaf .leaf) .leaf)) (.y .leaf .leaf))))) ?_
  decide +kernel

lemma focus4 : Band.Clear (Hull.apply Hull.discard) ⟨2199023255552,4398046511104⟩ ⟨1099511627776,2199023255552⟩ ⟨26388279066624,52776558133248⟩ := by
  refine Band.checked
    (.z (.y (.x (.z (.y (.x .leaf (.z .leaf (.y .leaf .leaf))) (.z .leaf (.x (.y .leaf (.x .leaf
      .leaf)) (.y .leaf .leaf)))) (.y (.x (.z .leaf (.y .leaf .leaf)) (.z .leaf .leaf)) (.x (.z
      (.y .leaf .leaf) (.y .leaf .leaf)) (.z .leaf .leaf)))) (.z (.y (.z .leaf .leaf) (.z .leaf
      .leaf)) (.y .leaf .leaf))) (.x (.z (.z .leaf (.y (.x (.y (.y .leaf .leaf) (.y .leaf .leaf))
      (.y .leaf .leaf)) (.x (.y (.z (.y .leaf .leaf) .leaf) (.x (.z (.y .leaf .leaf) (.y .leaf
      .leaf)) (.y .leaf .leaf))) .leaf))) (.y (.x (.z (.y .leaf .leaf) (.y .leaf .leaf)) (.y .leaf
      .leaf)) (.x (.z (.y .leaf (.z .leaf .leaf)) .leaf) .leaf))) (.z (.z .leaf .leaf) .leaf)))
      (.x (.y (.z (.y .leaf .leaf) (.y .leaf .leaf)) (.z (.z .leaf .leaf) .leaf)) .leaf)) ?_
  decide +kernel

lemma focus5 : Band.Clear (Hull.apply Hull.discard) ⟨4398046511104,8796093022208⟩ ⟨0,2199023255552⟩ ⟨0,52776558133248⟩ := by
  refine Band.checked
    (.z (.y (.x (.z (.y (.x .leaf (.z .leaf .leaf)) (.x (.z .leaf (.y .leaf (.x .leaf .leaf))) (.y
      .leaf (.z .leaf .leaf)))) (.y (.y .leaf .leaf) (.x (.z (.y .leaf .leaf) (.y .leaf .leaf))
      (.z .leaf .leaf)))) (.z (.y .leaf (.z .leaf .leaf)) (.y .leaf .leaf))) (.x (.y (.y (.y (.z
      (.x (.y (.z (.x .leaf .leaf) .leaf) .leaf) (.z .leaf .leaf)) (.z .leaf .leaf)) .leaf) .leaf)
      .leaf) .leaf)) (.y (.x (.z (.y .leaf (.z .leaf .leaf)) (.y .leaf .leaf)) (.z (.y .leaf
      .leaf) .leaf)) (.x (.z (.z (.y (.y .leaf .leaf) (.x .leaf .leaf)) .leaf) .leaf) .leaf))) ?_
  decide +kernel

lemma focus6 : Band.Clear (Hull.apply Hull.discard) ⟨0,4398046511104⟩ ⟨2199023255552,3298534883328⟩ ⟨0,26388279066624⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma focus7 : Band.Clear (Hull.apply Hull.discard) ⟨0,4398046511104⟩ ⟨3298534883328,3848290697216⟩ ⟨0,26388279066624⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
